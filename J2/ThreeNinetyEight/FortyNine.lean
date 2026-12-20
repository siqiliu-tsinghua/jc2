module

public import J2.ThreeNinetyEight.Table
public import J2.EightOrbits.End

/-! # The twenty-fourfold root above the single horizontal centre -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track49 (g : Routed P Q H z 2 3 99 33 99 33 4 1 33 3 24 ⟨99,11,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := EightOrbits.sheet g.toBranch
  exact h.impossible

end J2.ThreeNinetyEight
