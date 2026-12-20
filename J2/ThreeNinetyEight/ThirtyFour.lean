module

public import J2.ThreeNinetyEight.Table
public import J2.CubicPrime.Crossing
public import J2.CubicPrime.Large

/-! # The isolated sixteenfold root at degree 396 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track34 (g : Routed P Q H z 3 4 77 22 77 22 4 1 11 3 16 ⟨77,11,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,h,h0,hl⟩ := CubicPrime.focus g.toBranch (γ := 5) rfl rfl
    (l := 3) (by decide) (by decide +kernel)
  exact CubicPrime.sixteen CubicPrime.both37 h h0 hl

end J2.ThreeNinetyEight
