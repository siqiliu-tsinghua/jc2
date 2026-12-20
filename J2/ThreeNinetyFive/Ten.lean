module

public import J2.ThreeNinetyFive.Table
public import J2.CubicPrime.Crossing

/-! # The isolated tenfold root in the degree 392 crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track11 (g : Routed P Q H z 3 4 84 14 84 14 7 1 14 6 10 ⟨84,7,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,h,h0,hl⟩ := CubicPrime.focus g.toBranch (γ := 8) rfl rfl
    (l := 2) (by decide) (by decide +kernel)
  exact CubicPrime.ten h h0 hl

end J2.ThreeNinetyFive
