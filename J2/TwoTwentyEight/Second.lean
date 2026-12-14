module

public import J2.TwoTwentyEight.Squares

/-! # Excluding (152,228) by the split place and the two endpoint jets -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

theorem Twin.impossible (h : Twin P Q R f J) : False := by
  obtain ⟨A,hA,⟨c⟩⟩ := h.finite
  exact c.impossible

theorem second (h : Branch P Q H z 76 2 3 60 16 4 1 4 3 7) : False := by
  obtain ⟨_,_,_,_,_,t⟩ := Twin.input h
  exact t.impossible

end J2.TwoTwentyEight
