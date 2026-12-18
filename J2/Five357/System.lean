module

public import J2.Five357.Initial
public import J2.Check.Labels
public import J2.Check.Modular

/-! # A sparse certificate interface for the reduced bracket -/

@[expose] public section
noncomputable section
namespace J2.Five357
open Fold Check

variable {K : Type*} [Field K] {T : Board K} {r k m : ℕ}

def key (r k m : ℕ) := label ((r*8+k)*11+m)

def slot (r k m : ℕ) : Term :=
  if m = 0 then (1,initial r k)
  else if cell r k m then (key r k m,1) else (1,0)

def coord (T : Board K) (i : ℕ) := T (i/11/8) (i/11%8) (i%11)
def sample (T : Board K) (x : ℕ) := coord T (decode x)

def bracketLine (k m : ℕ) : Row :=
  (List.range (k+1)).flatMap fun a =>
    (List.range (m+1)).flatMap fun b =>
      pairRow (slot 0 a b) (slot 1 (k-a) (m-b)) (wtJac a b (k-a) (m-b))

def system (k m : ℕ) : Row :=
  if k = 8 then
    pairRow (slot 0 2 0) (slot 2 6 4) 1 ++ pairRow (slot 0 1 4) (slot 2 7 0) (-2)
  else if k = 9 then
    pairRow (slot 2 6 4) (slot 2 6 4) 1 ++ pairRow (slot 2 7 0) (slot 2 5 8) (-4)
  else if m ≤ 10 then
    bracketLine k m ++ pairRow (slot 2 k m) (1,1) (-1)
  else []

def cleared (db : Book) (xs : List ℕ) :=
  (List.range 3).all fun r => (List.range 8).all fun k => (List.range 10).all fun j =>
    !cell r k (j+1) || clears db xs (key r k (j+1))

namespace Reduced

private theorem append (σ : ℕ → K) (r s : Row) :
    rowValue σ (r ++ s) = rowValue σ r + rowValue σ s := by simp [rowValue]

variable (h : Reduced T)
include h

theorem read_slot (r k : ℕ) (hm : m ≤ 10) :
    (((slot r k m).2):K)*value (sample T) (slot r k m).1 = T r k m := by
  unfold slot
  split
  · subst m; simp [value_one,h.corner]
  split
  · rename_i he
    have ⟨hr,hk⟩ := small he
    simp only [Int.cast_one,one_mul]
    refine (value_wide (coord T) (by omega : (r*8+k)*11+m < 1536)).trans ?_
    unfold coord
    congr 1 <;> omega
  · rename_i he
    simp only [Int.cast_zero,zero_mul]
    exact (not_ne_iff.mp fun hn => he (h.sparse r k m hm hn)).symm

theorem eval_line (k : ℕ) (hm : m ≤ 10) :
    rowValue (sample T) (bracketLine k m) =
      Fold.row (T 0) (T 1) (Fold.coeffs wtJac) k m := by
  simp only [bracketLine,row_range,row_pair,Fold.row,Fold.coeffs]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b hb
  rw [h.read_slot 0 a ((Nat.le_of_lt_succ (Finset.mem_range.mp hb)).trans hm),
    h.read_slot 1 _ ((Nat.sub_le m b).trans hm)]

theorem solution : Solution (sample T) system := by
  intro k m
  unfold system
  split
  · rw [append,row_pair,row_pair,h.read_slot _ _ (by decide),h.read_slot _ _ (by decide),
      h.read_slot _ _ (by decide),h.read_slot _ _ (by decide)]
    push_cast
    linear_combination h.link
  split
  · rw [append,row_pair,row_pair,h.read_slot _ _ (by decide),h.read_slot _ _ (by decide),
      h.read_slot _ _ (by decide)]
    push_cast
    linear_combination h.square
  split
  · rename_i hm
    rw [append,h.eval_line _ hm,row_pair,h.read_slot _ _ hm,← h.jac _ _ hm]
    simp [value_one]
  · rfl

theorem impossible {db : Book} {xs : List ℕ} (hd : Holds (sample T) db)
    (hz : ∀ i ∈ xs, value (sample T) i = 0) (hc : cleared db xs = true) : False := by
  obtain ⟨⟨⟨r,hr⟩,⟨k,hk⟩,⟨j,hj⟩⟩,hn⟩ := h.alive
  change T r k (j+1) ≠ 0 at hn
  have he := h.sparse r k (j+1) hj hn
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc r
    (List.mem_range.mpr hr)) _ (List.mem_range.mpr hk)) _ (List.mem_range.mpr hj)
  simp only [he,Bool.not_true,Bool.false_or] at hh
  apply hn
  rw [← h.read_slot r k (show j+1 ≤ 10 from hj)]
  simp [slot,he,hd.clears hz hh]

end Reduced

end J2.Five357
