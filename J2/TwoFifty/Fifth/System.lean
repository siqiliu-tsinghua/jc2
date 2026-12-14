module

public import J2.TwoFifty.Fifth.Initial
public import J2.Check.Labels

/-! # A certificate interface for the three reduced systems -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open Fold Check

variable {K : Type*} [Field K] {T : Board K} {u : Stage} {r k m : ℕ}

def slot (u : Stage) (r k m : ℕ) : Term :=
  if m = 0 then (1,start u r k)
  else if cell u r k m then (label (r*100+k*10+m),1) else (1,0)

def coord (T : Board K) (i : ℕ) := T (i/100) (i%100/10) (i%10)
def sample (T : Board K) (x : ℕ) := coord T (decode x)

def line (u : Stage) (r s : ℕ) (w : Kernel ℤ) (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot u r a b) (slot u s (k-a) (m-b)) (w a b (k-a) (m-b))

def system (u : Stage) (k i : ℕ) : Row :=
  let m := i/10
  let r := i%10
  if 1 ≤ m ∧ m ≤ u.limit then
    if r = 4 then line u 4 10 (jacWeight 4 10) k m
    else if Root u r ∧ 6*k < precision (power r)+m then line u r 10 (logWeight 10 (power r)) k m
    else []
  else []

def cleared (u : Stage) (db : Book) (xs : List ℕ) :=
  [1,2,4,8,10].all fun r => (List.range 10).all fun k => (List.range u.limit).all fun j =>
    !cell u r k (j+1) || clears db xs (label (r*100+k*10+(j+1)))

namespace Reduced
variable (h : Reduced u T)
include h

theorem read_slot (r k : ℕ) (hm : m ≤ u.limit) :
    (((slot u r k m).2):K)*value (sample T) (slot u r k m).1 = T r k m := by
  have hl : u.limit ≤ 6 := by cases u <;> decide
  unfold slot
  split
  · subst m; simp [value_one,h.corner]
  split
  · rename_i he
    have ⟨hr,hk,_⟩ := cell_spec.mp he
    unfold Used Root at hr
    simp only [Int.cast_one,one_mul]
    refine (value_wide (coord T) (by omega : r*100+k*10+m < 1536)).trans ?_
    unfold coord
    congr 1 <;> omega
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k m hm hn)).symm

theorem eval_line (r s : ℕ) (w : Kernel ℤ) (k : ℕ) (hm : m ≤ u.limit) :
    rowValue (sample T) (line u r s w k m) =
      Fold.row (T r) (T s) (Fold.coeffs w) k m := by
  simp only [line,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot r a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hm),
    h.read_slot s _ ((Nat.sub_le m b).trans hm)]

theorem solution : Solution (sample T) (system u) := by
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
    (hz : ∀ i ∈ xs, value (sample T) i = 0) (hc : cleared u db xs = true) : False := by
  obtain ⟨⟨⟨r,hr⟩,⟨k,hk⟩,⟨j,hj⟩⟩,hn⟩ := h.alive
  change T r k (j+1) ≠ 0 at hn
  have he := h.sparse r k (j+1) hj hn
  have hm : r ∈ [1,2,4,8,10] := by
    have := (cell_spec.mp he).1
    simp only [Used,Root] at this
    simp; omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc r hm) _
    (List.mem_range.mpr hk)) _ (List.mem_range.mpr hj)
  simp only [he,Bool.not_true,Bool.false_or] at hh
  apply hn
  rw [← h.read_slot r k (show j+1 ≤ u.limit from hj)]
  simp [slot,he,hd.clears hz hh]

end Reduced

end J2.TwoFifty.Fifth
