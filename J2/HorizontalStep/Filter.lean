module

public import J2.HorizontalStep.Negative
public import J2.Path.RowSite

/-! # Horizontal distributions compatible with the inherited denominator -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Sieve Opposite
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q T H : Plane K} {z : K} {r s A b g M B u v D c k m lo hi : ℕ}

def HorizontalStep.rows (table : List Track) (r s A b m d : ℕ) : List (List ℕ) :=
  (table.filter fun w =>
    decide (w.candidate.g = A+b ∧ w.candidate.shape.r = r ∧ w.candidate.shape.s = s ∧
      w.height = b ∧ w.route.endpoint = m) &&
    w.horizontal.all fun n => decide (n = 0 ∨ b ≤ n) || initial d n b).map Track.horizontal

theorem Horizontal.mem_rows (h : Horizontal P Q T r s A b) (hc : Centered P Q r s A b m)
    (w : Branch P Q H z g r s M B u v D c k) (ht : b < m)
    (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    masses (row T) ∈ HorizontalStep.rows (afterNine lo hi) r s A b m (denominator D c) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,he,hm⟩ := h.routed (t := 0) (by rw [h.order_zero hc]; exact ht) hl hh
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨a.remaining_mem hm,?_⟩,
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ⟨rfl,rfl,rfl,rfl,he.trans (h.order_zero hc)⟩,?_⟩⟩,rfl⟩
  · rw [Bool.not_eq_true',← Bool.not_eq_true]
    intro hn
    simp only [Track.nine,track,Nat.add_sub_cancel] at hn
    exact nine_excludes a.centered.toNormal hn
  · apply List.all_eq_true.mpr
    intro n hn
    rw [Bool.or_eq_true]
    by_cases hp : n = 0 ∨ b ≤ n
    · exact Or.inl (decide_eq_true hp)
    obtain ⟨t,_,rfl⟩ := (masses_mem (row T)).mp hn
    exact Or.inr (HorizontalStep.permitted w h (t := t) (by omega) (by omega))

end J2
