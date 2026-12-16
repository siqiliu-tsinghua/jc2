module

public import J2.FiveRows.System
public import J2.Check.Modular

/-! # Checking that the solved free parameters cover the full finite system -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Check

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {db : Book} {xs : List ℕ}

def sweep (r n : ℕ) (db : Book) (xs : List ℕ) :=
  (List.range 16).all fun k => (List.range n).all fun j =>
    !cell r k (j+1) || clears db xs (label (number r k (j+1)))

def cleared (db : Book) (xs : List ℕ) :=
  (List.range 9).all fun r => sweep r (limit r) db xs

namespace Reduced
variable (h : Reduced T)
include h

theorem use_sweep (hd : Holds (values T) db) (hz : ∀ i ∈ xs, value (values T) i = 0)
    (hc : sweep r n db xs = true) (hm : 0 < m) (hm' : m ≤ n) (hl : m ≤ limit r) :
    T r k m = 0 := by
  by_contra hn
  have he := h.sparse r k m hl hn
  have ht := (cell_bounds hl he).2.1
  cases m with
  | zero => omega
  | succ j =>
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega))
    simp only [he,Bool.not_true,Bool.false_or] at hh
    apply hn
    rw [← h.read_slot r k hl]
    simp [slot,he,hd.clears hz hh]

theorem impossible (hd : Holds (values T) db) (hz : ∀ i ∈ xs, value (values T) i = 0)
    (hc : cleared db xs = true) : False := by
  obtain ⟨r,k,m,hm,hl,hn⟩ := h.alive
  have hr := (cell_bounds hl (h.sparse r k m hl hn)).1
  exact hn (h.use_sweep hd hz (List.all_eq_true.mp hc r (List.mem_range.mpr (by omega))) hm hl hl)

theorem flat (hd : Holds (values T) db) (hz : ∀ i ∈ xs, value (values T) i = 0)
    (hc : sweep 6 4 db xs = true) : Flat T := by
  intro k m hm hm'
  exact h.use_sweep hd hz hc hm hm' (by change m ≤ 9; omega)

end Reduced

end J2.FiveRows
