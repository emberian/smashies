-- SPDX-License-Identifier: AGPL-3.0-only
import Smashies.Vm.AccountWalk

namespace Smashies.WalkEval
open Smashies.Stm Smashies.Sbpf Smashies.AccountWalk Smashies.World Smashies.Layout

/-! Success semantics for the walker's Stm fragment. Addresses are offsets
from their respective regions. The cursor and lengths are mathematical
naturals. An out-of-bounds fault cannot add a successful path. The disjoint
pointer table is projected out of scalar memory. -/

abbrev Heap := UInt16 → Nat
def set (h : Heap) (p : UInt16) (x : Nat) : Heap := fun q => if q = p then x else h q

def val (b : ByteArray) (h : Heap) : Expr → Nat
  | .inputAddr => 0
  | .heapAddr p => p.toNat
  | .lit q => q.toNat
  | .loadHeap _ p => h p
  | .load .b1 x p => (b.get! (val b h x + p.toNat)).toNat
  | .load _ x p => (readU64LE b (val b h x + p.toNat)).toNat
  | .bin .add x y => val b h x + val b h y
  | .bin .lsh x y => val b h x <<< val b h y
  | .bin .and x (.lit 0xfffffffffffffff8) => (val b h x / 8) * 8
  | .bin _ _ _ => 0

def holds (b : ByteArray) (h : Heap) (t : Test) : Prop :=
  let x := val b h t.lhs
  let y := val b h t.rhs
  match t.cond with
  | .eq => x = y | .ne => x ≠ y | .le => x ≤ y | .lt => x < y
  | .ge => y ≤ x | .gt => y < x

inductive Eval (b : ByteArray) : Stm → Heap → Heap → Prop where
  | skip {h} : Eval b .nop h h
  | seq {s t h m k} : Eval b s h m → Eval b t m k → Eval b (.seq s t) h k
  | check {e t h} : holds b h t → Eval b (.must e t) h h
  | write {p x h} : Eval b (.storeHeap .b8 p x) h (set h p (val b h x))
  | table {p x h} : H_ACCT_PTRS.toNat ≤ val b h p → val b h p + 8 ≤ 12416 →
      Eval b (.store .b8 p 0 x) h h
  | yes {t s u h k} : holds b h t → Eval b s h k → Eval b (.ite t s u) h k
  | no {t s u h k} : ¬ holds b h t → Eval b u h k → Eval b (.ite t s u) h k
  | done {s t h k} : Eval b s h k → ¬ holds b k t → Eval b (.whileLoop s t) h k
  | more {s t h m k} : Eval b s h m → holds b m t → Eval b (.whileLoop s t) m k →
      Eval b (.whileLoop s t) h k

variable {b : ByteArray} {h k : Heap}

theorem splitSeq {s t : Stm} (run : Eval b (.seq s t) h k) :
    ∃ m, Eval b s h m ∧ Eval b t m k := by cases run; exact ⟨_,by assumption,by assumption⟩

theorem splitGuard {t : Test} {e : Int32} (run : Eval b (.must e t) h k) :
    holds b h t ∧ k = h := by cases run; exact ⟨by assumption,rfl⟩

theorem step (run : Eval b walkBody h k) :
    b.get! (h H_WALK_PTR) = 0xff ∧
    (readU64LE b (h H_WALK_PTR + ACCT_DATALEN_OFF)).toNat ≤ Smashies.SpliffAbi.SPLIFF_MAX_ACCT_DATA_LEN ∧
    k H_NUM_ACCTS = h H_NUM_ACCTS ∧ k H_WALK_IDX = h H_WALK_IDX + 1 ∧
    k H_WALK_PTR = nextAccountOffset (h H_WALK_PTR)
      (readU64LE b (h H_WALK_PTR + ACCT_DATALEN_OFF)).toNat := by
  unfold walkBody at run
  simp only [Stm.all, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil] at run
  obtain ⟨m,g,run⟩ := splitSeq run
  obtain ⟨marker,eq⟩ := splitGuard g
  subst m
  obtain ⟨m,g,run⟩ := splitSeq run
  obtain ⟨len,eq⟩ := splitGuard g
  subst m
  obtain ⟨m,table,run⟩ := splitSeq run
  have : m = h := by cases table; rfl
  subst m
  obtain ⟨_,p,i⟩ := splitSeq run
  cases p
  cases i
  change (b.get! (h H_WALK_PTR + 0)).toNat = (0xff : UInt8).toNat at marker
  rw [Nat.add_zero] at marker
  refine ⟨UInt8.toNat_inj.mp marker, len, rfl, rfl, ?_⟩
  change (h H_WALK_PTR + 10343 + (readU64LE b (h H_WALK_PTR + ACCT_DATALEN_OFF)).toNat) / 8 * 8 = _
  unfold nextAccountOffset ACCT_DATA_OFF ACCT_RESIZE_PAD
  dsimp only
  omega

end Smashies.WalkEval
