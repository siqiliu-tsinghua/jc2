module

public import J2.IntegralAxis.Five

/-! # The integral cubic and quartic angle with root degree 5 -/

@[expose] public section
namespace J2.TwoSixty

theorem third {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (g : Branch P Q H z 66 3 4 55 11 11 2 11 9 5) : False := by
  obtain ⟨_,_,_,_,h⟩ := IntegralAxis.five g
  exact h.no_five

end J2.TwoSixty
