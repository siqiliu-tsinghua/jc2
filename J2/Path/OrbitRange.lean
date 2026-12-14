module

public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # Bounding all orbital multiplicities in an integral crossing -/

@[expose] public section
noncomputable section
namespace J2.Branch
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {r s M B g u D c k l : ℕ}

/-- Control the masses of all roots including zero. The marked orbit need
not be the unique one of its multiplicity. -/
theorem orbit_range (h : Branch P Q H z g r s M B u 1 D c k)
    (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u 1 D c k).corners r s).all (fun t =>
      t.2.all fun i => decide (i ≤ l ∨ i = k)) = true) :
    (GD.unitLeading (col H)).rootMultiplicity (z^u) = k ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ l ∨
      (GD.unitLeading (col H)).rootMultiplicity t = k := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero u h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    exact Or.inl (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hn.trans_lt h₀)))
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ l
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

end J2.Branch
