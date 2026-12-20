module

public import J2.ThreeNinetyFive.Table
public import J2.TripleSeven.End

/-! # The conjugate triples of degrees 140 and 392 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track1 (g : Routed P Q H z 5 14 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩) : False :=
  TripleSeven.at392 g.toBranch

end J2.ThreeNinetyFive
