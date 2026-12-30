-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.AccountWalk

namespace Smashies.Custody

open Smashies.Sbpf Smashies.Stm Smashies.Layout Smashies.AccountWalk Smashies.World

def num (n : Nat) : Expr := .lit n.toUInt64
def rd (p : Expr) (o : Nat := 0) (w : MemWidth := .b8) : Expr := .load w p o.toUInt16
def ix (o : Nat) (w : MemWidth := .b8) := rd (ixPtr 0) o w
def byte (o : Nat) := ix o .b1
def get (i o : Nat) (w : MemWidth := .b8) := rd (acctDataAddr i) o w
def put (i o : Nat) (x : Expr) : Stm := .store .b8 (acctDataAddr i) o.toUInt16 x
def save (o : Nat) (x : Expr) : Stm := .storeHeap .b8 o.toUInt16 x
def tmp (o : Nat) : Expr := .loadHeap .b8 o.toUInt16
def ptr (o : Nat) : Expr := .heapAddr o.toUInt16
def test (op : JmpCond) (a b : Expr) : Test := ⟨op, a, b⟩
def check (op : JmpCond) (a b : Expr) (err := ERR_INVALID_IX_DATA) : Stm :=
  .must err (test op a b)
def equal (a b : Expr) (err := ERR_WRONG_OWNER) : Stm := .memeq32 err a b
def count (n : Nat) := check .eq (.loadHeap .b8 H_NUM_ACCTS) (num n) ERR_NOT_ENOUGH_ACCOUNTS
def size (n : Nat) := check .eq ixLen (num n)
def typed (i len : Nat) (tag : UInt64) : Stm := .all [
  requireOwnedByProgram i, check .eq (acctDataLen i) (num len) ERR_UNINITIALIZED,
  check .eq (get i 0) (.lit tag) ERR_UNINITIALIZED]
def fresh (i len : Nat) : Stm := .all [
  requireWritable i, requireOwnedByProgram i,
  check .eq (acctDataLen i) (num len) ERR_UNINITIALIZED,
  check .eq (get i 0) 0 ERR_ALREADY_INITIALIZED, requireSigner i]
def vault : Stm := typed 1 VAULT_DATA_LEN MAGIC_VAULT_U64
def bindVault (i : Nat) (off := 8) :=
  equal (acctDataAddr i off) (acctKeyAddr 1) ERR_CROSS_VAULT_MISMATCH
def slot : Expr := .loadHeap .b8 H_CLOCK_BUF
def now : Expr := .loadHeap .b8 (H_CLOCK_BUF + 32)
def clock : Stm := .all [.getClock H_CLOCK_BUF, check .lt now 0x8000000000000000 ERR_CLOCK_WINDOW_SKEW]
def orWords (p : Expr) : Expr :=
  .bin .or (.bin .or (rd p) (rd p 8)) (.bin .or (rd p 16) (rd p 24))
def fixedKey (addr : Expr) (words : List UInt64) : Stm :=
  .all (words.zipIdx.map fun (v,j) => check .eq (rd addr (8*j)) (.lit v) ERR_WRONG_OWNER)

-- TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA and the Pyth receiver
-- rec5EKMGg6MxZYaMdyBfgwp4d5rB9T1VQH5pJv5LtFJ, in little endian words.
def tokenId := tokenWords
-- XkeTXo1125vz5H9svJpGiw4JvLbN8VmMu9cmMvspump
def dreggMintWords : List UInt64 := [
  7323689049599172615, 10172563150206521884, 3396025760062767061, 1123919731909510205]
def receiverId : List UInt64 := [5235143551577929484,10415420326261382075,
  143827615436950359,9320261880232527078]

def descriptor (base j : Nat) (addr len : Expr) : Stm :=
  .all [save (base + 16*j) addr, save (base + 16*j + 8) len]
def digest (tag : UInt8) (fields : List (Expr × Nat)) (out : Expr) : Stm :=
  .all ([.storeHeap .b1 H_HASH_TMP (.lit tag.toUInt64),
    descriptor H_SHA_DESCS.toNat 0 (ptr H_HASH_TMP.toNat) 1] ++
    fields.zipIdx.map (fun ((p,n),i) => descriptor H_SHA_DESCS.toNat (i+1) p (num n)) ++
    [.sha256 H_SHA_DESCS (num (fields.length+1)) out])

-- C ABI. At most four 16-byte SolAccountMeta and four 56-byte SolAccountInfo.
def ci := 12416
def metas := ci + 40
def infos := metas + 64
def payload := infos + 224
def groups := payload + 56
def rent := groups + 16
def pre := rent + 24

theorem cpi_space :
    H_ACCT_PTRS.toNat + MAX_ACCOUNTS * 8 = ci ∧
    ci + 40 = metas ∧ metas + 4*16 = infos ∧ infos + 4*56 = payload ∧
    payload + 56 = groups ∧ groups + 16 = rent ∧ rent + 24 = pre ∧
    pre + 40 ≤ 13056 ∧ 13056 + 1024 < HEAP_SIZE := by decide

def cAccount (j i : Nat) (w s : Bool) : Stm :=
  let m := metas + j*16
  let a := infos + j*56
  .all [
    save m (acctKeyAddr i), save (m+8) (num (w.toNat + s.toNat*256)),
    save a (acctKeyAddr i), save (a+8) (acctPtr i + num ACCT_LAMPORTS_OFF),
    save (a+16) (acctDataLen i), save (a+24) (acctDataAddr i),
    save (a+32) (acctOwnerAddr i), save (a+40) 0,
    save (a+48) (.bin .and (rd (acctPtr i) ACCT_SIGNER_OFF .b4) 0xffffff)]

def invoke (program n len k : Nat) : Stm := .all [
  save ci (acctKeyAddr program), save (ci+8) (ptr metas), save (ci+16) (num n),
  save (ci+24) (ptr payload), save (ci+32) (num len),
  descriptor groups 0 (.heapAddr H_PDA_SEEDS) (num k),
  .invokeSigned ci.toUInt16 infos.toUInt16 n.toUInt16 groups.toUInt16 (if k == 0 then 0 else 1)]

def seed := descriptor H_PDA_SEEDS.toNat
def derive (i k : Nat) : Stm := .all [
  .findPda H_PDA_SEEDS k.toUInt16 progIdPtr (.heapAddr H_PDA_OUT) (.heapAddr H_PDA_BUMP),
  equal (acctKeyAddr i) (.heapAddr H_PDA_OUT) ERR_INVALID_PDA_SEEDS,
  seed k (.heapAddr H_PDA_BUMP) 1]
-- The seed and oracle observation survive calls that use the CPI workspace.
def authoritySeed := H_PDA_BUMP.toNat + 8
def oraclePrice := authoritySeed + 8
def oracleTime := oraclePrice + 8
def oracleConfidence := oracleTime + 8

def authority (i : Nat) : Stm := .all [
  save authoritySeed (.lit (strToU64LE "smash-va")), seed 0 (ptr authoritySeed) 8,
  seed 1 (acctKeyAddr 1) 32, derive i 2]

def dreggAuthority (recordIdx authIdx : Nat) : Stm := .all [
  save authoritySeed (.lit (strToU64LE "smash-dr")), seed 0 (ptr authoritySeed) 8,
  seed 1 (acctKeyAddr recordIdx) 32, derive authIdx 2]

/-- System CreateAccountAllowPrefund, paying only the rent shortfall.
The PDA seed descriptors and bump must have been installed by derive. -/
def createPda (i sys len : Nat) : Stm := .all [
  requireSigner 0, requireWritable 0, requireWritable i,
  check .eq (orWords (acctKeyAddr sys)) 0 ERR_WRONG_OWNER,
  check .eq (orWords (acctOwnerAddr i)) 0 ERR_ALREADY_INITIALIZED,
  check .eq (acctDataLen i) 0 ERR_ALREADY_INITIALIZED,
  .getRent rent.toUInt16, check .gt (tmp rent) 0, check .le (tmp rent) 0x100000000,
  .ite (test .eq (tmp (rent+8)) 0x4000000000000000)
    (save rent (tmp rent * 2)) (check .eq (tmp (rent+8)) 0x3ff0000000000000),
  save pre (tmp rent * num (len + 128)), save payload 13,
  save (payload+12) (num len), copy32 (ptr (payload+20)) progIdPtr,
  cAccount 0 i true true,
  .ite (test .lt (acctLamports i) (tmp pre))
    (.all [save (payload+4) (tmp pre - acctLamports i), cAccount 1 0 true true, invoke sys 2 52 4])
    (.all [save (payload+4) 0, invoke sys 1 52 4]),
  requireOwnedByProgram i, check .eq (acctDataLen i) (num len), check .eq (get i 0) 0]

def mint (i : Nat) : Stm := .all [
  fixedKey (acctOwnerAddr i) tokenId, check .eq (acctDataLen i) 82,
  check .eq (get i 45 .b1) 1, check .eq (get i 46 .b4) 0]
/-- A native SPL balance must be backed above its stored rent reserve. -/
def nativeMintWords : List UInt64 := [9548101793880775430,3873122370134698235,
  6141761017446253786,72057594053697688]

def tokenState (i : Nat) : Stm := .all [
  check .eq (get i SPL_OFF_STATE .b1) 1,
  .ite (test .eq (get i 109 .b4) 0) .nop (.all [
    check .eq (get i 109 .b4) 1, fixedKey (acctDataAddr i SPL_OFF_MINT) nativeMintWords,
    check .ge (acctLamports i) (get i 113) ERR_RESERVE_UNDERFLOW,
    check .ge (acctLamports i - get i 113) (get i SPL_OFF_AMOUNT) ERR_RESERVE_UNDERFLOW])]

def token (i m a : Nat) : Stm := .all [
  fixedKey (acctOwnerAddr i) tokenId, check .eq (acctDataLen i) (num SPL_TOKEN_DATA_LEN),
  equal (acctDataAddr i SPL_OFF_MINT) (acctKeyAddr m),
  equal (acctDataAddr i SPL_OFF_OWNER) (acctKeyAddr a),
  tokenState i]
def reserve (i m a : Nat) : Stm := .all [
  token i m a, check .eq (get i 72 .b4) 0 ERR_WRONG_OWNER,
  check .eq (get i 129 .b4) 0 ERR_WRONG_OWNER]

/-- Classic SPL TransferChecked. Snapshot both sides before CPI and reload
both afterwards. No guest writes into either token account. -/
def checkedTransfer (withdraw : Bool) (user escrow m auth program : Nat)
    (amt : Expr) (bindAuthority : Stm) : Stm :=
  let src := if withdraw then escrow else user
  let dst := if withdraw then user else escrow
  let s := get src SPL_OFF_AMOUNT
  let d := get dst SPL_OFF_AMOUNT
  .all [
    requireWritable user, requireWritable escrow, fixedKey (acctKeyAddr program) tokenId,
    mint m, token user m 0, reserve escrow m auth, bindAuthority,
    save pre s, save (pre+8) d, check .ge s amt ERR_RESERVE_UNDERFLOW,
    cAccount 0 src true false, cAccount 1 m false false, cAccount 2 dst true false,
    cAccount 3 (if withdraw then auth else 0) false true,
    .storeHeap .b1 payload.toUInt16 12, save (payload+1) amt,
    .storeHeap .b1 (payload+9).toUInt16 (get m 44 .b1),
    invoke program 4 10 (if withdraw then 3 else 0),
    check .le s (tmp pre) ERR_RESERVE_UNDERFLOW,
    check .eq (tmp pre - s) amt ERR_RESERVE_UNDERFLOW,
    check .ge d (tmp (pre+8)) ERR_RESERVE_UNDERFLOW,
    check .eq (d - tmp (pre+8)) amt ERR_RESERVE_UNDERFLOW]

def transfer (withdraw : Bool) (amt : Expr) : Stm :=
  checkedTransfer withdraw 3 4 5 6 7 amt
    (.all [authority 6, equal (acctKeyAddr 6) (acctDataAddr 1 V_OFF_AUTHORITY)])

def confidence := tmp oracleConfidence
def price := tmp oraclePrice
def published := tmp oracleTime
/-- Accept only full, recent PriceUpdateV2 records of the configured feed.
For exponent -8 round price down to micros. Limit confidence to 1%. -/
def oracle (i : Nat) : Stm := .all [
  fixedKey (acctOwnerAddr i) receiverId, check .eq (acctDataLen i) (num PYTH_DATA_LEN),
  check .eq (get i 0) (.lit PYTH_DISCRIMINATOR), check .eq (get i 40 .b1) 1 ERR_STALE_ORACLE,
  equal (acctDataAddr i PYTH_FEED) (acctDataAddr 1 V_OFF_PYTH_FEED) ERR_STALE_ORACLE,
  check .lt (get i PYTH_PRICE) 0x8000000000000000 ERR_STALE_ORACLE,
  check .le (get i PYTH_CONF) (.bin .div (get i PYTH_PRICE) 100) ERR_STALE_ORACLE,
  save oracleConfidence (get i PYTH_CONF),
  .ite (test .eq (get i PYTH_EXP .b4) 0xfffffff8)
    (.all [save oraclePrice (.bin .div (get i PYTH_PRICE) 100),
      save oracleConfidence (.bin .div (confidence + .bin .mod (get i PYTH_PRICE) 100 + 99) 100)])
    (.all [check .eq (get i PYTH_EXP .b4) 0xfffffffa ERR_STALE_ORACLE, save oraclePrice (get i PYTH_PRICE)]),
  check .gt price 0 ERR_STALE_ORACLE, check .gt price confidence ERR_STALE_ORACLE,
  save oracleTime (get i PYTH_TIME), check .ge now published ERR_STALE_ORACLE,
  check .le (now - published) 30 ERR_STALE_ORACLE]

def priceLo := price - confidence
def priceHi := price + confidence

/-- Count j in [0,15) for which confidence > floor(price*j/10000).
Splitting price at 10000 avoids overflow even for the largest i64. -/
def regime (dst counter : Nat) : Stm :=
  let j := tmp counter
  let threshold := (.bin .div price 10000 : Expr) * j +
    .bin .div ((.bin .mod price 10000 : Expr) * j) 10000
  .all [save dst (.bin .mod (.bin .div slot 9000) 16 * 16), save counter 0,
    .whileLoop (.all [.ite (test .gt confidence threshold) (save dst (tmp dst + 1)) .nop,
      save counter (j + 1)]) (test .lt j 15)]

end Smashies.Custody
