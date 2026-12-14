module

public import J2.TwoTwentyEight.First
public import J2.Path.Apply

/-! # The direct elevenfold column of height eighteen -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R G : Plane K} {f : Polynomial K} {z J v : K} {i j l : ℕ}

theorem fourth (g : Routed P Q H z 3 4 51 18 51 18 3 1 3 2 11 ⟨51,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,d⟩ := TwoTwentyEight.Full.input (p := 5) g.toBranch
    (by decide) rfl (by decide +kernel)
  exact d.impossible (by decide)

end J2.TwoSeventyThree
