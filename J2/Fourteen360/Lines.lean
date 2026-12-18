module

public import J2.Fourteen360.Slots

/-! # Sparse integer rows for the radial equation -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Check

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

def baseRow (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot 0 a b) (slot 1 (k-a) (m-b)) (kernel 9 15 a b (k-a) (m-b))

def shiftRow (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot 2 a (b+1)) (slot 1 (k-a) (m-b)) (kernel 12 20 a b (k-a) (m-b))

def sourceRow (k m : ℕ) : Row :=
  if k = 11 then pairRow (key 3 0 1 ^ m,1) (1,1)
    (-3*seed 0 4*seed 1 7*↑((6:ℕ).choose m)) else []

def convolution (r i j m : ℕ) (w : ℤ) : Row :=
  (List.range (m+1)).flatMap fun b => pairRow (slot r i b) (slot 0 j (m-b)) w

theorem append_row (σ : ℕ → K) (r s : Row) :
    rowValue σ (r ++ s) = rowValue σ r + rowValue σ s := by simp [rowValue]

namespace Reduced

variable (h : Reduced F G L)
include h

theorem eval_base (k : ℕ) (hm : m ≤ 8) :
    rowValue (sample F G L) (baseRow k m) =
      Fold.row F G (Fold.coeffs (kernel 9 15)) k m := by
  simp only [baseRow,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot 0 a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hm),
    h.read_slot 1 _ ((Nat.sub_le m b).trans hm)]
  rfl

theorem eval_shift (k : ℕ) (hm : m+1 ≤ 8) :
    rowValue (sample F G L) (shiftRow k m) =
      L*Fold.row F G (Fold.coeffs (kernel 12 20)) k m := by
  simp only [shiftRow,row_range,row_pair,Fold.row,Fold.coeffs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  have ht := Finset.mem_range.mp hb
  rw [h.read_slot 2 a (by omega),h.read_slot 1 _ (by omega)]
  simp only [board,delay]
  ring

theorem eval_source (k m : ℕ) :
    rowValue (sample F G L) (sourceRow k m) = -rightSide F G L k m := by
  unfold sourceRow rightSide
  split
  · rw [row_pair,value_one,value_pow,h.read_weight,lead,h.headF,h.headG]
    push_cast
    ring
  simp [rowValue]

theorem eval_conv (r i j : ℕ) (hm : m ≤ 8) (w : ℤ) :
    rowValue (sample F G L) (convolution r i j m w) =
      (w:K)*conv (board F G L r i) (F j) m := by
  simp only [convolution,row_range,row_pair,conv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot r i ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hm),
    h.read_slot 0 _ ((Nat.sub_le m b).trans hm),mul_assoc]
  rfl

end Reduced

end J2.Fourteen360
