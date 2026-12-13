module

public import J2.Path.Crossing
public import J2.Cover.Orbit

/-! # Bounding multiplicities away from the chosen root in a column -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    {g r s M B u D c k l : ℕ}

theorem Branch.other_orders (h : Branch P Q H z g r s M B u 1 D c k)
    (hd : D < c*(l+1))
    (hl : ∀ p ∈ (Sieve.Edge.mk M B u 1 D c k).corners r s,
      ∀ j ∈ p.2, j ≤ l ∨ B < j+k)
    (t : K) (ht : t ≠ z^u) : (col H).rootMultiplicity t ≤ l := by
  by_cases he : t = 0
  · rw [he]
    by_contra! hh
    exact hd.not_ge ((Nat.mul_le_mul_left c hh).trans h.col_zero.2)
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hw := Cover.two_orders h.col_ne ht
  rw [h.col_degree,← GD.unit_order h.col_ne,← GD.unit_order h.col_ne (z^u),
    hh.order he,hh.order (pow_ne_zero _ h.root_ne),pow_one,pow_one,hz] at hw
  rw [← GD.unit_order h.col_ne,hh.order he,pow_one]
  by_contra! hn
  have hm := (Opposite.masses_mem L).mpr
    ⟨t,(GD.root_mem hh.ne).mpr (Nat.zero_lt_of_lt hn),rfl⟩
  exact (hl _ (h.corners ho hz) _ hm).elim hn.not_ge hw.not_gt

end J2
