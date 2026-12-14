module

public import J2.TwoTwentyFive.First.Initial
public import J2.Check.Labels

/-! # A sparse integer system representing the reduced layers -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Fold Check

variable {K : Type*} [Field K] {T : Board K} {r k m : ℕ}

def slot (r k m : ℕ) : Term :=
  if m = 0 then (1,start r k)
  else if cell r k m then (label (r*100+k*10+m),1) else (1,0)

def coord (T : Board K) (i : ℕ) := T (i/100) (i%100/10) (i%10)
def sample (T : Board K) (x : ℕ) := coord T (decode x)

def line (r s : ℕ) (w : Kernel ℤ) (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot r a b) (slot s (k-a) (m-b)) (w a b (k-a) (m-b))

def system (k i : ℕ) : Row :=
  let m := i/10
  let r := i%10
  if 1 ≤ m ∧ m ≤ 6 then
    if r = 5 then line 5 9 (jacWeight 5 9) k m
    else if (r = 1 ∨ r = 2) ∧ 6*k < 5*r+5+m then line r 9 (logWeight 9 r) k m
    else []
  else []

def cleared (db : Book) (xs : List ℕ) :=
  [1,2,5,9].all fun r => (List.range 10).all fun k => (List.range 6).all fun j =>
    !cell r k (j+1) || clears db xs (label (r*100+k*10+(j+1)))

namespace Reduced
variable (h : Reduced T)
include h

theorem read_slot (r k : ℕ) (hm : m ≤ 6) :
    (((slot r k m).2):K)*value (sample T) (slot r k m).1 = T r k m := by
  unfold slot
  split
  · subst m; simp [value_one,h.corner]
  split
  · rename_i he
    have ht := cell_spec.mp he
    simp only [Int.cast_one,one_mul]
    refine (value_wide (coord T) (by omega : r*100+k*10+m < 1536)).trans ?_
    unfold coord
    congr 1 <;> omega
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k m hm hn)).symm

theorem eval_line (r s : ℕ) (w : Kernel ℤ) (k : ℕ) (hm : m ≤ 6) :
    rowValue (sample T) (line r s w k m) =
      Fold.row (T r) (T s) (Fold.coeffs w) k m := by
  simp only [line,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot r a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hm),
    h.read_slot s _ ((Nat.sub_le m b).trans hm)]

theorem solution : Solution (sample T) system := by
  intro k i
  simp only [system]
  split
  · rename_i he
    split
    · rw [h.eval_line _ _ _ _ he.2,h.jac _ _ he.2 (.inr (by omega))]
    split
    · rename_i hh
      rw [h.eval_line _ _ _ _ he.2,h.moment _ hh.1 _ _ he.2 hh.2]
    · rfl
  · rfl

theorem impossible {db : Book} {xs : List ℕ} (hd : Holds (sample T) db)
    (hz : ∀ i ∈ xs, value (sample T) i = 0) (hc : cleared db xs = true) : False := by
  obtain ⟨⟨⟨r,hr⟩,⟨k,hk⟩,⟨j,hj⟩⟩,hn⟩ := h.alive
  change T r k (j+1) ≠ 0 at hn
  have he := h.sparse r k (j+1) hj hn
  have hm : r ∈ [1,2,5,9] := by simpa using (cell_spec.mp he).1
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc r hm) _
    (List.mem_range.mpr hk)) _ (List.mem_range.mpr hj)
  simp only [he,Bool.not_true,Bool.false_or] at hh
  apply hn
  rw [← h.read_slot r k (show j+1 ≤ 6 from hj)]
  simp [slot,he,hd.clears hz hh]

end Reduced

end J2.TwoTwentyFive.Full
