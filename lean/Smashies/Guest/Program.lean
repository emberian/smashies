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

def handlers : List Stm := [
  initVault, writePage, sealPage, SpliffPages.abort, verifyStage1Fn, verifyStage2Fn,
  funded false, shieldTransfer, funded true, createPrivateOrder, privateOrder false,
  privateOrder true, crossMiniPair, transition ACT_AMM_SWAP, transition ACT_PARTITION_MINT,
  transition ACT_PARTITION_REDEEM,
  PerpGuest.transition ACT_PERP_LP, PerpGuest.transition ACT_PERP_OPEN,
  PerpGuest.transition ACT_PERP_SETTLE, PerpGuest.transition ACT_PERP_EXPIRE,
  propTransition, DreggLease.keeperRegister, DreggLease.keeperLeaseOpen,
  DreggLease.keeperLeaseClaim, DreggLease.keeperLeaseClose, rolloverTree,
  fillExternalDex, delegatedCancel, requestExit, forceExit,
  TachyonGuest.initShard, TachyonGuest.rollover, crossMiniProp, PerpGuest.initServerless,
  TachyonGuest.burnAndSettle]

theorem dispatch_slots : handlers.length + 1 = appendIndex := by decide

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
