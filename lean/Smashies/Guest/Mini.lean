-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Roots

namespace Smashies.Mini
open Sbpf Stm Layout AccountWalk Custody Roots SpliffAbi

def createPrivateOrder : Stm := .all [
  requireCountGe 8, size 1, ready ACT_CREATE_ORDER 0 2 3, optionalObservation 8, fresh 7 ORDER_DATA_LEN,
  context 2 [(acctKeyAddr 7,32)],
  put 7 0 (.lit MAGIC_ORDER_U64), put 7 O_OFF_STATUS (num ORDER_STATUS_ACTIVE),
  copy32 (acctDataAddr 7 O_OFF_VAULT) (acctKeyAddr 1),
  copy32 (acctDataAddr 7 O_ID) (acctKeyAddr 7),
  copy32 (acctDataAddr 7 O_OFF_POLICY_ROOT) (statement 2 + num S_POLICY),
  copy32 (acctDataAddr 7 O_ESCROW) (statement 2 + num S_CM1),
  put 7 O_GENERATION 0, put 7 O_LAST_SLOT 0, settle 0 2 3 4 6]

def liveOrder (r o : Nat) (crossing := false) (pool := false) : Stm := .all [
  requireWritable o, typed o ORDER_DATA_LEN MAGIC_ORDER_U64, bindVault o O_OFF_VAULT,
  check .eq (get o O_OFF_STATUS) (num ORDER_STATUS_ACTIVE) ERR_ORDER_NOT_ACTIVE,
  equal (acctKeyAddr o) (acctDataAddr o O_ID),
  equal (acctDataAddr o O_OFF_POLICY_ROOT) (statement r + num S_POLICY) 208,
  context r ([(acctDataAddr o O_ID,32),(acctDataAddr o O_ESCROW,48)] ++
    if crossing then [(ixPtr 1,32)]
    else if pool then [(acctKeyAddr 9,32),(acctDataAddr 9 VENUE_STATE,32),(ixPtr 1,32)]
    else [])]

def finishOrder (r o : Nat) (cancel : Bool) : Stm := .all [
  check .lt (get o O_GENERATION) 0xffffffffffffffff 106,
  put o O_GENERATION (get o O_GENERATION + 1), put o O_LAST_SLOT slot,
  .ite (test .eq (rd (statement r) S_BRANCH .b1) 128)
    (copy32 (acctDataAddr o O_ESCROW) (statement r + num S_CM1))
    (put o O_OFF_STATUS (num (if cancel then ORDER_STATUS_CANCELLED else ORDER_STATUS_SMASHED)))]

def privateOrder (cancel : Bool) : Stm := .all [
  if cancel then requireCountGe 8 else requireCountGe 10, size (if cancel then 1 else 33),
  ready (if cancel then ACT_CANCEL_ORDER else ACT_FILL_ORDER) 0 2 3,
  if cancel then optionalObservation 8 else .all [
    countOrEpoch 10,
    requireWritable 9, typed 9 POOL_LEN MAGIC_POOL, bindVault 9,
    equal (acctDataAddr 1 V_POOL) (acctKeyAddr 9) 208,
    check .le (rd (statement 2) S_ASSET .b1) 1,
    check .ne (orWords (acctDataAddr 9 VENUE_STATE)) 0 208,
    check .ne (orWords (ixPtr 1)) 0 208,
    SpliffVerifierAsm.distinctHash (acctDataAddr 9 VENUE_STATE) (ixPtr 1) 208],
  liveOrder 2 7 false (!cancel),
  clock, if cancel then .nop else .all [oracle 8, observation 2,
    copy32 (acctDataAddr 9 VENUE_STATE) (ixPtr 1)],
  finishOrder 2 7 cancel, settle 0 2 3 4 6]

def crossMiniPair : Stm := .all [
  requireCountGe 15, size 33, check .ne (orWords (ixPtr 1)) 0,
  ready ACT_CROSS_PAIR 0 2 3, ready ACT_CROSS_PAIR 9 10 11, countOrEpoch 15,
  liveOrder 2 7 true, liveOrder 10 14 true,
  check .eq (rd (statement 2) S_ASSET .b1 + rd (statement 10) S_ASSET .b1) 1 208,
  clock, oracle 8, observation 2, observation 10,
  finishOrder 2 7 false, finishOrder 10 14 false,
  -- Run every CPI before crediting account zero. A later CPI would
  -- resync that payer without seeing the corresponding scratch debit.
  burnPair 2 4 6, burnPair 10 12 6,
  finishPair 0 2 3, finishPair 9 10 11]

end Smashies.Mini
