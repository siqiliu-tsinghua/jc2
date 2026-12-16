module

public import J2.FourClusters.End
public import J2.ThreeTwentyThree.Table

/-! # Four clusters on the three-to-four side -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem first (g : Routed P Q H z 3 4 64 16 12 4 4 1 4 3 3
    ⟨64,8,[(⟨64,16,13,3,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := FourClusters.reduce g
  exact h.exclude

end J2.ThreeTwentyThree
