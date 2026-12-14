module

public import J2.IntegralAxis.Four

/-! # The integral cubic and quartic angle with root degree 4 -/

@[expose] public section
namespace J2.TwoSixty

theorem second {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (g : Branch P Q H z 65 3 4 52 13 13 3 13 10 4) : False := by
  obtain ⟨_,_,_,_,h⟩ := IntegralAxis.four g
  exact h.no_four

end J2.TwoSixty
