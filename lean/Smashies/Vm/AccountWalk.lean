-- SPDX-License-Identifier: AGPL-3.0-only
-- Account walk, shared accessors and authenticated proof transport.
import Smashies.Guest.Layout
import Smashies.Spliff.SpliffAbi
import Smashies.Vm.Stm
import Smashies.System.World

namespace Smashies.AccountWalk

open Smashies.Sbpf
open Smashies.Layout
open Smashies.Stm
open Smashies.World

/-! ### 1. Scratch Heap & Account Record Helpers -/

-- Dedicated loop-local scratch, disjoint from the account pointer table.
def H_WALK_IDX  : UInt16 := 8208
def H_WALK_PTR  : UInt16 := 8216
def H_TMP_U64_A : UInt16 := 8224
def H_TMP_U64_B : UInt16 := 8232
def H_TMP_HASH1 : UInt16 := 8240 -- 32B (`8240..8272`)

def acctPtr (i : Nat) : Expr := .loadHeap .b8 (H_ACCT_PTRS + (8 * i).toUInt16)
def acctKeyAddr (i : Nat) : Expr := acctPtr i + .lit ACCT_KEY_OFF.toUInt64
def acctOwnerAddr (i : Nat) : Expr := acctPtr i + .lit ACCT_OWNER_OFF.toUInt64
def acctLamports (i : Nat) : Expr := .load .b8 (acctPtr i) ACCT_LAMPORTS_OFF.toUInt16
def acctDataLen (i : Nat) : Expr := .load .b8 (acctPtr i) ACCT_DATALEN_OFF.toUInt16
def acctDataAddr (i : Nat) (off : Nat := 0) : Expr := acctPtr i + .lit (ACCT_DATA_OFF + off).toUInt64

def ixPtr (off : Nat := 0) : Expr := .loadHeap .b8 H_IX_PTR + .lit off.toUInt64
def ixLen : Expr := .loadHeap .b8 H_IX_LEN
def progIdPtr : Expr := .loadHeap .b8 H_PROG_ID_PTR

def requireCountGe (n : Nat) : Stm :=
  .must ERR_NOT_ENOUGH_ACCOUNTS { cond := .ge, lhs := .loadHeap .b8 H_NUM_ACCTS, rhs := .lit n.toUInt64 }

def requireSigner (i : Nat) : Stm :=
  .must ERR_MISSING_SIGNATURE { cond := .ne, lhs := .load .b1 (acctPtr i) ACCT_SIGNER_OFF.toUInt16, rhs := 0 }

def requireWritable (i : Nat) : Stm :=
  .must ERR_WRONG_OWNER { cond := .ne, lhs := .load .b1 (acctPtr i) ACCT_WRITABLE_OFF.toUInt16, rhs := 0 }

def requireOwnedByProgram (i : Nat) : Stm :=
  .memeq32 ERR_WRONG_OWNER (acctOwnerAddr i) progIdPtr

def requireDataLenGe (i : Nat) (minBytes : Nat) : Stm :=
  .must ERR_UNINITIALIZED { cond := .ge, lhs := acctDataLen i, rhs := .lit minBytes.toUInt64 }

def copy32 (dst src : Expr) : Stm :=
  .memcpyWords dst src (.lit 4)

/-- Compute `SHA-256(ptr[0..len])` into `outPtr` via `SYS_SOL_SHA256` (`1` slice descriptor). -/
def sha256Single (dataPtr dataLen outPtr : Expr) : Stm := Stm.all [
  .storeHeap .b8 H_SHA_DESCS dataPtr,
  .storeHeap .b8 (H_SHA_DESCS + 8) dataLen,
  .sha256 H_SHA_DESCS (.lit 1) outPtr
]

/-- Compute `SHA-256(tag_byte || left32 || right32)` into `outPtr` via `SYS_SOL_SHA256` (`3` slice descriptors). -/
def sha256TaggedPair (tag : UInt8) (left32 right32 outPtr : Expr) : Stm := Stm.all [
  .storeHeap .b1 H_HASH_TMP (.lit tag.toUInt64),
  .storeHeap .b8 H_SHA_DESCS (.heapAddr H_HASH_TMP),
  .storeHeap .b8 (H_SHA_DESCS + 8) (.lit 1),
  .storeHeap .b8 (H_SHA_DESCS + 16) left32,
  .storeHeap .b8 (H_SHA_DESCS + 24) (.lit 32),
  .storeHeap .b8 (H_SHA_DESCS + 32) right32,
  .storeHeap .b8 (H_SHA_DESCS + 40) (.lit 32),
  .sha256 H_SHA_DESCS (.lit 3) outPtr
]

/-- Close `targetIdx` and refund 100% of its lamports to `beneficiaryIdx` (checked non-overflow!). -/
def closeAccountAndRefund (beneficiaryIdx targetIdx : Nat) : Stm :=
  let benLamp := acctLamports beneficiaryIdx
  let tgtLamp := acctLamports targetIdx
  let sumLamp := benLamp + tgtLamp
  Stm.all [
    .storeHeap .b8 H_TMP_U64_A sumLamp,
    .must ERR_FEE_OVERFLOW { cond := .ge, lhs := .loadHeap .b8 H_TMP_U64_A, rhs := benLamp },
    .store .b8 (acctPtr beneficiaryIdx) ACCT_LAMPORTS_OFF.toUInt16 (.loadHeap .b8 H_TMP_U64_A),
    .store .b8 (acctPtr targetIdx) ACCT_LAMPORTS_OFF.toUInt16 0,
    .store .b8 (acctPtr targetIdx) ACCT_DATALEN_OFF.toUInt16 0,
    -- Zero 32-byte owner (assigns closed account back to System Program `11111..111`) + zero magic word!
    .store .b8 (acctPtr targetIdx) (ACCT_OWNER_OFF + 0).toUInt16 0,
    .store .b8 (acctPtr targetIdx) (ACCT_OWNER_OFF + 8).toUInt16 0,
    .store .b8 (acctPtr targetIdx) (ACCT_OWNER_OFF + 16).toUInt16 0,
    .store .b8 (acctPtr targetIdx) (ACCT_OWNER_OFF + 24).toUInt16 0,
    .store .b8 (acctPtr targetIdx) ACCT_DATA_OFF.toUInt16 0
  ]

/-! ### 2. Entrypoint Account Deserializer (`walkAccountsStm`) -/

def walkBody : Stm :=
  let curPtr := Expr.loadHeap .b8 H_WALK_PTR
  let curIdx := Expr.loadHeap .b8 H_WALK_IDX
  let dlen := Expr.load .b8 curPtr ACCT_DATALEN_OFF.toUInt16
  -- `nextPtr = (curPtr + 10343 + dlen) & ~7` (`10343 = 88 + 10240 + 8 + 7`)!
  let nextPtr := Expr.bin .and (curPtr + .lit 10343 + dlen) (.lit 0xFFFFFFFFFFFFFFF8)
  let tableSlotAddr := Expr.heapAddr H_ACCT_PTRS + Expr.bin .lsh curIdx (.lit 3)
  Stm.all [
    -- Reject aliases within this invocation before reading the account length.
    .must ERR_DUPLICATE_ACCOUNT { cond := .eq, lhs := .load .b1 curPtr 0, rhs := .lit 0xFF },
    .must ERR_INVALID_IX_DATA { cond := .le, lhs := dlen, rhs := .lit Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN.toUInt64 },
    .store .b8 tableSlotAddr 0 curPtr,
    .storeHeap .b8 H_WALK_PTR nextPtr,
    .storeHeap .b8 H_WALK_IDX (curIdx + 1)
  ]

def walkMore : Test :=
  { cond := .lt, lhs := .loadHeap .b8 H_WALK_IDX, rhs := .loadHeap .b8 H_NUM_ACCTS }

def readIxStm : Stm :=
  let curPtr := Expr.loadHeap .b8 H_WALK_PTR
  Stm.all [
    .storeHeap .b8 H_IX_LEN (.load .b8 curPtr 0),
    .must ERR_INVALID_IX_DATA { cond := .ge, lhs := ixLen, rhs := 1 },
    .must ERR_INVALID_IX_DATA { cond := .le, lhs := ixLen, rhs := .lit 32768 },
    .storeHeap .b8 H_IX_PTR (curPtr + .lit 8),
    .storeHeap .b8 H_PROG_ID_PTR (curPtr + .lit 8 + ixLen)
  ]

def walkAccountsStm : Stm :=
  let numAccts := Expr.loadHeap .b8 H_NUM_ACCTS
  Stm.all [
    .storeHeap .b8 H_NUM_ACCTS (.load .b8 .inputAddr 0),
    .must ERR_INVALID_IX_DATA { cond := .le, lhs := numAccts, rhs := .lit MAX_ACCOUNTS.toUInt64 },
    .storeHeap .b8 H_WALK_IDX 0,
    .storeHeap .b8 H_WALK_PTR (.inputAddr + .lit 8),
    .ite { cond := .gt, lhs := numAccts, rhs := 0 }
      (.whileLoop walkBody walkMore)
      .nop,
    readIxStm
  ]

end Smashies.AccountWalk
