-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Roots

namespace Smashies.Mini
open GuestDsl Sbpf Stm Layout AccountWalk Custody Roots SpliffAbi

def createPrivateOrderFrame : FrameM Stm :=
  let order := freshRw "order" 7 ORDER_DATA_LEN
  .all [
    requireCountGe 8, ready ACT_CREATE_ORDER 0 2 3, optionalObservation 8, order.guard,
    .ite (test .eq ixLen 1) (context 2 [(order.key,32)]) (.all [
      size 97, context 2 [(order.key,32),(ixPtr 1,96)],
      check .ne (orWords (ixPtr 1)) 0, check .ne (orWords (ixPtr 33)) 0,
      check .ne (orWords (ixPtr 65)) 0,
      order.copyWords O_CANCEL_AUTH (ixPtr 1) 12]),
    order.put 0 (.lit MAGIC_ORDER_U64), order.put O_OFF_STATUS (num ORDER_STATUS_ACTIVE),
    order.copy O_OFF_VAULT (acctKeyAddr 1),
    order.copy O_ID order.key,
    order.copy O_OFF_POLICY_ROOT (statement 2 + num S_POLICY),
    order.copy O_ESCROW (statement 2 + num S_CM1),
    order.put O_GENERATION 0, order.put O_LAST_SLOT 0, settle 0 2 3 4 6]

def createPrivateOrder := runFrame createPrivateOrderFrame

def orderRw (o : Nat) := typedAcctRw "order" o ORDER_DATA_LEN MAGIC_ORDER_U64

def activeOrder (order : Acct "order" .rw) : Stm :=
  .all [order.guard, bindVault order.idx O_OFF_VAULT,
  check .eq (order.get O_OFF_STATUS) (num ORDER_STATUS_ACTIVE) ERR_ORDER_NOT_ACTIVE,
  equal order.key (order.data O_ID)]

def orderHeader (r : Nat) (order : Acct "order" .rw) : Stm := .all [
  activeOrder order,
  equal (order.data O_OFF_POLICY_ROOT) (statement r + num S_POLICY) 208]

def orderContext (r : Nat) (order : Acct "order" .rw) (extra : List (Expr × Nat)) : FrameM Stm := .all [
  orderHeader r order,
  context r ([(order.data O_ID,32),(order.data O_ESCROW,48)] ++ extra)]

def liveOrder (r : Nat) (order : Acct "order" .rw) (crossing := false) (pool := false) : FrameM Stm :=
  orderContext r order (
    if crossing then [(ixPtr 1,32)]
    else if pool then [(acctKeyAddr 9,32),(acctDataAddr 9 VENUE_STATE,32),(ixPtr 1,32)]
    else [])

def finishOrder (r : Nat) (order : Acct "order" .rw) (cancel : Bool) : Stm :=
  .all [
    check .lt (order.get O_GENERATION) 0xffffffffffffffff 106,
    order.put O_GENERATION (order.get O_GENERATION + 1), order.put O_LAST_SLOT slot,
    .ite (test .eq (rd (statement r) S_BRANCH .b1) 128)
      (order.copy O_ESCROW (statement r + num S_CM1))
      (order.put O_OFF_STATUS (num (if cancel then ORDER_STATUS_CANCELLED else ORDER_STATUS_SMASHED)))]

def privateOrderFrame (cancel : Bool) : FrameM Stm :=
  let order := orderRw 7
  let pool := typedAcctRw "pool" 9 POOL_LEN MAGIC_POOL
  .all [
    if cancel then requireCountGe 8 else requireCountGe 10, size (if cancel then 1 else 33),
    ready (if cancel then ACT_CANCEL_ORDER else ACT_FILL_ORDER) 0 2 3,
    if cancel then optionalObservation 8 else .all [
      countOrEpoch 10,
      pool.guard, bindVault 9,
      equal (vaultRw.data V_POOL) pool.key 208,
      check .le (rd (statement 2) S_ASSET .b1) 1,
      check .ne (orWords (pool.data VENUE_STATE)) 0 208,
      check .ne (orWords (ixPtr 1)) 0 208,
      SpliffVerifierAsm.distinctHash (pool.data VENUE_STATE) (ixPtr 1) 208],
    liveOrder 2 order false (!cancel),
    clock, if cancel then Stm.nop else .all [oracle 8, observation 2,
      pool.copy VENUE_STATE (ixPtr 1)],
    finishOrder 2 order cancel, settle 0 2 3 4 6]

def privateOrder (cancel : Bool) := runFrame (privateOrderFrame cancel)

def crossMiniPairFrame : FrameM Stm :=
  let order := orderRw 7
  let second := orderRw 14
  .all [
    requireCountGe 15, size 33, check .ne (orWords (ixPtr 1)) 0,
    ready ACT_CROSS_PAIR 0 2 3, ready ACT_CROSS_PAIR 9 10 11, countOrEpoch 15,
    liveOrder 2 order true, liveOrder 10 second true,
    check .eq (rd (statement 2) S_ASSET .b1 + rd (statement 10) S_ASSET .b1) 1 208,
    clock, oracle 8, observation 2, observation 10,
    finishOrder 2 order false, finishOrder 10 second false,
    -- Run every CPI before crediting account zero. A later CPI would
    -- resync that payer without seeing the corresponding scratch debit.
    burnPair 2 4 6, burnPair 10 12 6,
    finishPair (signerRw 0) (receiptRw 2) (scratchRw 3),
    finishPair (signerRw 9) (receiptRw 10) (scratchRw 11)]

def crossMiniPair := runFrame crossMiniPairFrame

/-- A maker can supply a cancel proof to a bearer without sharing the
    spend key. The order creation receipt fixes both refund commitments. -/
def delegatedCancelFrame : FrameM Stm := withBytes 32 fun hash =>
  let order := orderRw 7
  .all [
    requireCountGe 8, size 33, ready ACT_CANCEL_ORDER 0 2 3, optionalObservation 8,
    orderContext 2 order [(order.data O_CANCEL_AUTH,32)],
    check .ne (orWords (ixPtr 1)) 0, check .ne (orWords (order.data O_CANCEL_AUTH)) 0,
    taggedHash TAG_CANCEL_PK [(ixPtr 1,32),(order.key,32)] hash.addr,
    equal hash.addr (order.data O_CANCEL_AUTH) ERR_MISSING_SIGNATURE,
    equal (statement 2 + num S_CM0) (order.data O_REFUND0) ERR_ZERO_RUG_INBOX,
    equal (statement 2 + num S_CM1) (order.data O_REFUND1) ERR_ZERO_RUG_INBOX,
    clock, finishOrder 2 order true, settle 0 2 3 4 6]

def delegatedCancel := runFrame delegatedCancelFrame

private def dexToken (i : Nat) (mintKey : Expr) : Stm := .all [
  fixedKey (acctOwnerAddr i) tokenId, check .eq (acctDataLen i) (num SPL_TOKEN_DATA_LEN),
  tokenState i, equal (acctDataAddr i SPL_OFF_MINT) mintKey]

private def dexReserve (i : Nat) (side : Expr) : Stm := .all [
  requireWritable i,
  .ite (test .eq side 0)
    (equal (acctKeyAddr i) (vaultRw.data V_OFF_RESERVE_ATA))
    (equal (acctKeyAddr i) (vaultRw.data V_RESERVE_B)),
  dexToken i (vaultRw.data V_MINT_A + side*32),
  equal (acctDataAddr i SPL_OFF_OWNER) (acctKeyAddr 11),
  check .eq (get i 72 .b4) 0 ERR_WRONG_OWNER, check .eq (get i 129 .b4) 0 ERR_WRONG_OWNER]

/-- The four inner metas are the counterparty's sell destination and buy
    inventory, the vault buy reserve and Token. No outer signer, vault
    authority, sell reserve, order, or receipt is forwarded to the router. -/
private def route : Stm := .all [
  cAccount 0 13 false false, cAccount 1 14 true false, cAccount 2 10 true false,
  cAccount 3 12 false false, save ci (acctKeyAddr 15), save (ci+8) (ptr metas),
  save (ci+16) 4, save (ci+24) (ixPtr 73), save (ci+32) (ixLen-73),
  .invokeSigned ci.toUInt16 infos.toUInt16 4 groups.toUInt16 0]

def fillExternalDexFrame : FrameM Stm :=
  withBytes 32 fun lot => withWord fun sellBefore => withWord fun buyBefore => withWord fun dstBefore =>
  let order := orderRw 7
  let side := rd (statement 2) S_ASSET .b1
  let sold := ix 9
  let received := ix 17
  let x := get 9 SPL_OFF_AMOUNT
  let y := get 10 SPL_OFF_AMOUNT
  let debit := vaultRw.data V_OFF_POOL_BAL + side*8
  let credit := vaultRw.data V_OFF_POOL_BAL + (1-side)*8
  .all [
    count 16, check .gt ixLen 73, check .le ixLen (num V1_PACKET_BYTES),
    ready ACT_FILL_ORDER 0 2 3, check .le side 1, clock, oracle 8, observation 2,
    check .eq (ix 1) (.lit (strToU64LE "SPLFDEX1")), check .gt sold 0, check .gt received 0,
    check .le slot (ix 25) ERR_ORDER_EXPIRED, check .eq (ix 33) (get 1 V_DECIMALS_A .b2),
    check .ne (orWords (ixPtr 41)) 0,
    .ite (test .eq side 1)
      (taggedHash TAG_CROSS_LOT [(ixPtr 17,8),(ixPtr 9,8),(ixPtr 41,32)] lot.addr)
      (taggedHash TAG_CROSS_LOT [(ixPtr 9,16),(ixPtr 41,32)] lot.addr),
    orderContext 2 order [(acctKeyAddr 15,32),lot.slice,(ixPtr 1,40)],
    fixedKey (acctKeyAddr 12) tokenId, equal (acctKeyAddr 11) (vaultRw.data V_OFF_AUTHORITY),
    SpliffVerifierAsm.distinctHash (acctKeyAddr 15) progIdPtr,
    dexReserve 9 side, dexReserve 10 (1-side), requireWritable 13, requireWritable 14,
    dexToken 13 (acctDataAddr 9), dexToken 14 (acctDataAddr 10),
    check .ge x (rd debit) ERR_RESERVE_UNDERFLOW, check .ge (rd debit) sold ERR_RESERVE_UNDERFLOW,
    check .ge y (rd credit) ERR_RESERVE_UNDERFLOW,
    sellBefore.set x, buyBefore.set y, dstBefore.set (get 13 SPL_OFF_AMOUNT),
    authority 11, cAccount 0 9 true false, cAccount 1 13 true false, cAccount 2 11 false true,
    Stm.storeHeap .b1 payload.toUInt16 3, save (payload+1) sold, invoke 12 3 9 3,
    check .ge (get 13 SPL_OFF_AMOUNT) dstBefore.get ERR_RESERVE_UNDERFLOW,
    check .eq (get 13 SPL_OFF_AMOUNT - dstBefore.get) sold ERR_RESERVE_UNDERFLOW,
    route, dexReserve 9 side, dexReserve 10 (1-side),
    check .le x sellBefore.get ERR_RESERVE_UNDERFLOW, check .eq (sellBefore.get-x) sold ERR_RESERVE_UNDERFLOW,
    check .ge y buyBefore.get ERR_RESERVE_UNDERFLOW, check .eq (y-buyBefore.get) received ERR_SLIPPAGE_FLOOR,
    check .ge (rd credit + received) (rd credit) ERR_FEE_OVERFLOW,
    vaultRw.putIndexed V_OFF_POOL_BAL (side*8) (rd debit - sold),
    vaultRw.putIndexed V_OFF_POOL_BAL ((1-side)*8) (rd credit + received),
    check .ge x (rd debit) ERR_RESERVE_UNDERFLOW, check .ge y (rd credit) ERR_RESERVE_UNDERFLOW,
    finishOrder 2 order false, settle 0 2 3 4 6]

def fillExternalDex := runFrame fillExternalDexFrame

end Smashies.Mini
