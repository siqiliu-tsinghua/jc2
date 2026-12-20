module

public import J2.FourHundred.Table
public import J2.WideTriple.EightEnd

/-! # The triple root for the ratio seventeen to twenty-five -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track2 (g : Routed P Q H z 17 25 12 4 12 4 4 1 4 3 3 ⟨12,4,[]⟩) : False :=
  WideTriple.Eight.exclude g.toBranch

end J2.FourHundred
