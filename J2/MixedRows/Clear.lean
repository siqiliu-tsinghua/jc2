module

public import J2.MixedRows.System
public import J2.Check.Rewrite

/-! # Using the surviving row to certify the last substitution -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Fold Check

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {db : Book} {xs : List ℕ}

def sweep (r n : ℕ) (db : Book) (xs : List ℕ) :=
  (List.range 17).all fun k => (List.range n).all fun j =>
    !cell r k (j+1) || clears db xs (label (number r k (j+1)))

def cleared (db : Book) (xs : List ℕ) :=
  (List.range 11).all fun r => sweep r 11 db xs

namespace Reduced
variable (h : Reduced T)
include h

theorem use_sweep (hd : Holds (values T) db) (hz : ∀ i ∈ xs, value (values T) i = 0)
    (hc : sweep r n db xs = true) (hm : 0 < m) (hm' : m ≤ n) (hl : m ≤ 11) :
    T r k m = 0 := by
  by_contra hn
  have he := h.sparse r k m (fun _ => hl) hn
  have ht := (bounds (fun _ => hl) he).2.1
  cases m with
  | zero => omega
  | succ j =>
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega))
    simp only [he,Bool.not_true,Bool.false_or] at hh
    apply hn
    rw [← h.read_slot r k hl]
    simp [slot,he,hd.clears hz hh]

theorem impossible [CharP K 103] (hd : Holds (values T) db) (hz : ∀ i ∈ xs, value (values T) i = 0)
    (hc : cleared db xs = true) : False := by
  obtain ⟨r,k,m,hm,hl,hn⟩ := h.live
  have hr := (bounds (fun _ => hl) (h.sparse r k m (fun _ => hl) hn)).1
  exact hn (h.use_sweep hd hz (List.all_eq_true.mp hc r (List.mem_range.mpr (by omega))) hm hl hl)

end Reduced

end J2.MixedRows
