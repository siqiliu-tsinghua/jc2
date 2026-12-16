module

public import J2.TwoTwentyEight.First
public import J2.Path.Apply

/-! # The prime nineteen obstruction at height twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem eleven (g : Routed P Q H z 3 4 60 21 60 21 3 1 3 2 11 ⟨60,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,d⟩ := TwoTwentyEight.Full.input (p := 6) g.toBranch
    (by decide) rfl (by decide +kernel)
  exact d.impossible (by decide)

end J2.ThreeTwentyNine
