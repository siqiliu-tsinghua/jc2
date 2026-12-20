module

public import J2.DoubleThirteen.Close

/-! # The two conjugate thirteenfold points of degree 396 -/

@[expose] public section
namespace J2.ThreeNinetyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track50 (h : Routed P Q H z 2 3 99 33 99 33 7 2 33 5 13 ⟨99,33,[]⟩) : False :=
  DoubleThirteen.contradiction h.toBranch

end J2.ThreeNinetyEight
