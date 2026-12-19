module

public import J2.ThreeEightyFour.HalfConclude
public import J2.Path.Witness

/-! # Exclusion of the twenty-threefold root in row 27 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track27 (g : Routed P Q H z 2 3 100 28 100 28 4 1 12 3 23 ⟨100,4,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,t⟩ := Half.column g.toBranch
  exact t.impossible

end J2.ThreeEightyFour
