module

public import J2.Fourteen360.Lines

/-! # Solutions and the finite contradiction criterion -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold Check

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

def equation (k m : ℕ) : Row :=
  if k ≤ 15 then
    baseRow k (m+1) ++ shiftRow k m ++ sourceRow k (m+1)
  else if k = 16 then
    if 5 ≤ m+1 then
      pairRow (slot 0 2 (m+1)) (1,1) 12 ++ pairRow (slot 3 1 (m+1)) (1,1) (-5)
    else []
  else if k = 17 then
    convolution 0 1 1 (m+1) 1 ++ pairRow (slot 3 1 (m+1)) (1,1) (-1)
  else if k = 18 then
    pairRow (slot 0 3 (m+1)) (1,1) 27 ++ convolution 0 1 2 (m+1) (-18) ++
      convolution 3 1 1 (m+1) 5 ++ pairRow (slot 3 0 1) (slot 3 2 m) (-1) ++
      pairRow (slot 3 2 (m+1)) (1,1) (-1)
  else if k = 19 then
    pairRow (slot 3 2 (m+1)) (1,1) 1 ++ pairRow (slot 3 0 1) (slot 3 3 m) (-1) ++
      pairRow (slot 3 3 (m+1)) (1,1) (-1)
  else pairRow (slot 3 0 1) (slot 0 (k-20) m) 1 ++ pairRow (slot 2 (k-20) (m+1)) (1,1) (-1)

def system (k : ℕ) : ℕ → Row
  | 0 => []
  | m+1 => if m+1 ≤ 8 then equation k m else []

def cleared (db : Book) (xs : List ℕ) :=
  clears db xs (key 3 0 1) && (List.range 2).all fun r =>
    (List.range 11).all fun k => (List.range 8).all fun j =>
      !cell r k (j+1) || clears db xs (key r k (j+1))

namespace Reduced

variable (h : Reduced F G L)
include h

theorem row_zero (k : ℕ) (hm : m+1 ≤ 8) : rowValue (sample F G L) (equation k m) = 0 := by
  have hu : m ≤ 8 := by omega
  have h₀ : F 0 0 = 1 := by rw [h.headF]; norm_num [seed]
  unfold equation
  split
  · rename_i hk
    rw [append_row,append_row,h.eval_base _ hm,h.eval_shift _ hm,h.eval_source]
    change leftSide F G L k (m+1) + -rightSide F G L k (m+1) = 0
    rw [h.jac k _ hk hm,add_neg_cancel]
  split
  · split
    · rename_i hl
      have he := h.quadratic _ hl hm
      rw [second,h₀] at he
      simp only [append_row,row_pair,h.read_slot _ _ hm,value_one,board]
      push_cast
      linear_combination he
    · rfl
  split
  · rw [append_row,h.eval_conv _ _ _ hm,row_pair,h.read_slot _ _ hm]
    simp [board,value_one]
  split
  · simp only [append_row,row_pair,h.eval_conv _ _ _ hm,h.read_slot _ _ hm,
      h.read_slot _ _ hu,h.read_slot 3 0 (by decide : 1 ≤ 8),value_one,board,
      ite_true,undo,third,h₀]
    push_cast
    ring
  split
  · simp only [append_row,row_pair,h.read_slot _ _ hm,h.read_slot _ _ hu,
      h.read_slot 3 0 (by decide : 1 ≤ 8),value_one,board,ite_true,undo]
    push_cast
    ring
  simp only [append_row,row_pair,h.read_slot _ _ hm,h.read_slot _ _ hu,
    h.read_slot 3 0 (by decide : 1 ≤ 8),value_one,board,ite_true,delay]
  push_cast
  ring

theorem solution : Solution (sample F G L) system := by
  intro k m
  cases m with
  | zero => rfl
  | succ m =>
    rw [system]
    split
    · exact h.row_zero _ ‹_›
    · rfl

theorem impossible {db : Book} {xs : List ℕ} (hd : Holds (sample F G L) db)
    (hz : ∀ i ∈ xs, value (sample F G L) i = 0) (hc : cleared db xs = true) : False := by
  rw [cleared,Bool.and_eq_true] at hc
  have he (r k m : ℕ) (hr : r < 2) (hm : m+1 ≤ 8) :
      board F G L r k (m+1) = 0 := by
    by_contra hn
    have hs := h.sparse r k hm hn
    have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc.2 _
      (List.mem_range.mpr hr)) _ (List.mem_range.mpr (small hs).2)) _ (List.mem_range.mpr hm)
    simp only [hs,Bool.not_true,Bool.false_or] at hh
    apply hn
    rw [← h.read_slot _ _ hm]
    simp [slot,hs,hd.clears hz hh]
  rcases h.alive with hn|⟨k,m,hl,hm,hn⟩
  · exact hn (h.read_weight.symm.trans (hd.clears hz hc.1))
  cases m with
  | zero => omega
  | succ m =>
    exact hn.elim (fun hv => hv (he 0 k m (by decide) hm))
      (fun hv => hv (he 1 k m (by decide) hm))

end Reduced

end J2.Fourteen360
