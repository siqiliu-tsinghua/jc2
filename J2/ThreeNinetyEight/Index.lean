module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.Descendants

/-! # Paths excluded by incompatible common indices -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track37 (g : Routed P Q H z 2 3 99 33 84 30 3 1 6 2 24 ⟨99,33,[(⟨99,33,5,1,33⟩,[3])]⟩) : False :=
  CommonRow.exclude g.toBranch 2 (by decide +kernel)

end J2.ThreeNinetyEight
