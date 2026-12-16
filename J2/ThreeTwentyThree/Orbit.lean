module

public import J2.SevenEight.End
public import J2.Path.Covered
public import J2.ThreeTwentyThree.Table

/-! # Three conjugate triple roots of the seven-to-eight corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem orbit (g : Routed P Q H z 7 8 30 10 30 10 10 3 10 7 3 ⟨30,10,[]⟩) : False := by
  exact SevenEight.exclude g.toBranch

end J2.ThreeTwentyThree
