module

public import J2.SevenOrbit.Finish

/-! # The two ends of the fourfold seven-root orbit at degree 264 -/

@[expose] public section
namespace J2.TwoSixty

theorem fourth {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (g : Routed P Q H z 2 3 56 32 56 32 2 1 8 1 28 ⟨56,8,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,_,h⟩ := SevenOrbit.realize g
  exact h.impossible

end J2.TwoSixty
