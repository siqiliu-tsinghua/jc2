module

public import J2.ThreeNinetyEight.FiftyOne
import J2.ThreeNinetyEight.TwentyTwoThree
import J2.ThreeNinetyEight.TwentyTwoSimple

/-! # The sixfold branch at slope eleven over two -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track52 (g : Routed P Q H z 2 3 110 22 110 22 11 2 22 9 6 ⟨110,22,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,hw,h|h⟩ := TwentyTwo.remaining g
  · exact TwentyTwo.no33 h hw
  exact TwentyTwo.no77 h hw

end J2.ThreeNinetyEight
