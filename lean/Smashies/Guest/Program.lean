-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Guest.Venues
import Smashies.Guest.Tachyon
import Smashies.Guest.PerpGuest
import Smashies.Guest.DreggLease
import Smashies.Vm.SbpfDecode
import Smashies.Guest.SpliffVerifierAsm

namespace Smashies.Program
open Smashies.Sbpf Smashies.Stm Smashies.Layout Smashies.AccountWalk
open Smashies.Custody Smashies.Roots Smashies.Mini Smashies.Venues

open Smashies.SpliffPages Smashies.SpliffVerifierAsm Smashies.SpliffAbi

open GuestDsl

def handlerFrames : List (FrameM Stm) := [
  initVault, writePageFrame, sealPageFrame, SpliffPages.abort, verifyStage1Frame, verifyStage2Fn,
  fundedFrame false, shieldTransferFrame, fundedFrame true, createPrivateOrderFrame, privateOrderFrame false,
  privateOrderFrame true, crossMiniPairFrame, transitionFrame ACT_AMM_SWAP, transitionFrame ACT_PARTITION_MINT,
  transitionFrame ACT_PARTITION_REDEEM,
  PerpGuest.transitionFrame ACT_PERP_LP, PerpGuest.transitionFrame ACT_PERP_OPEN,
  PerpGuest.transitionFrame ACT_PERP_SETTLE, PerpGuest.transitionFrame ACT_PERP_EXPIRE,
  propTransitionFrame, DreggLease.keeperRegister, DreggLease.keeperLeaseOpenFrame,
  DreggLease.keeperLeaseClaimFrame, DreggLease.keeperLeaseClose, rolloverTreeFrame,
  fillExternalDexFrame, delegatedCancelFrame, requestExitFrame, forceExitFrame,
  TachyonGuest.initShardFrame, TachyonGuest.rolloverFrame, crossMiniPropFrame, PerpGuest.initServerlessFrame,
  TachyonGuest.burnAndSettleFrame]

def handlers : List Stm := handlerFrames.map fun m => runFrame m

/-- Include the out-of-line path walk, which can use more space than
the calling handler. The verifier's static buffers are in heapRegions. -/
def scratchPeak :=
  (TachyonGuest.splitPathFrame :: handlerFrames).foldl (fun peak m => max peak (highWater m)) H_SCRATCH_BASE

theorem all_handlers_scratch_within_heap :
    scratchPeak ≤ H_SCRATCH_LIMIT ∧ H_SCRATCH_LIMIT ≤ 32768 := by decide +kernel

theorem dispatch_slots : handlers.length + 1 = appendIndex := by decide

/-- The allocation peak alone cannot distinguish the two modes of each
builder. Check the emitted statements at their actual dispatch indices. -/
theorem handler_modes :
    handlers[IX_SETTLE_BASE + ACT_SHIELD_DEPOSIT - 1]? = some (funded false) ∧
    handlers[IX_SETTLE_BASE + ACT_SHIELD_WITHDRAW - 1]? = some (funded true) ∧
    handlers[IX_SETTLE_BASE + ACT_FILL_ORDER - 1]? = some (privateOrder false) ∧
    handlers[IX_SETTLE_BASE + ACT_CANCEL_ORDER - 1]? = some (privateOrder true) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem venue_dispatch :
    handlers[IX_SETTLE_BASE + ACT_PROP_AMM - 1]? = some propTransition ∧
    handlers[IX_CROSS_MINI_PROP - 1]? = some crossMiniProp ∧
    handlers[IX_REQUEST_EXIT - 1]? = some requestExit ∧
    handlers[IX_FORCE_EXIT - 1]? = some forceExit :=
  ⟨rfl,rfl,rfl,rfl⟩

def dispatch : Stm := .all ([
    walkAccountsStm, check .ge (byte 0) 1, check .le (byte 0) (num handlers.length),
    .ite (test .eq (byte 0) (num IX_TACHYON_BURN_AND_SETTLE))
      (.callFn IX_TACHYON_BURN_AND_SETTLE 0 0 0 0) .nop] ++
  (List.range (handlers.length - 1)).map fun i =>
    .ite (test .eq (byte 0) (num (i+1))) (.callFn (i+1) 0 0 0 0) .nop)

def subroutine (s : Stm) : Code := .seq s.compile (.ops [.alu64Imm .mov r0 0])

def functions : List Code :=
  [compileEntryFunction dispatch] ++ handlers.map subroutine ++
    [appendPairFn,fp3MulAdd,nttFn,normsFn,macFn,canonFn,adjointFn,eqFn,expandFn,
      subroutine TachyonGuest.splitPath]

def build := assembleChecked functions rodata
def elf : ByteArray := build.toOption.getD ByteArray.empty

end Smashies.Program
