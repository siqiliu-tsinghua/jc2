module

public import J2.IntegralTwo.Exclude

/-! # The sole remaining path at degree 325 -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open IntegralTwo

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem fourteenth (g : Routed P Q H z 2 5 52 13 52 13 13 3 13 10 4 ⟨52,13,[]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := IntegralTwo.four g.toBranch
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := h.data
  obtain ⟨_,_,_,_,_,_,_,hw⟩ := hh.window
  exact hw.impossible

end J2.ThreeTwentyNine
