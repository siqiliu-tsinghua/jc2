module

public import J2.FourHundred.Table
public import J2.CommonRow.Descendants

/-! # Paths excluded by incompatible common indices -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track30 (g : Routed P Q H z 3 4 70 30 70 30 5 2 10 3 10 ⟨70,10,[]⟩) : False :=
  CommonRow.exclude g.toBranch 2 (by decide +kernel)

theorem track32 (g : Routed P Q H z 3 4 80 20 80 20 5 1 20 4 10 ⟨80,5,[]⟩) : False :=
  CommonRow.exclude g.toBranch 2 (by decide +kernel)

end J2.FourHundred
