module

public import J2.ThreeNinetyEight.Table
import J2.DoubleOctuple.End

/-! # The two moving eightfold centres on the 110 by 22 side -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track12 (g : Routed P Q H z 2 3 110 22 33 11 4 1 11 3 8 ⟨110,22,[(⟨110,22,7,1,22⟩,[11])]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := DoubleOctuple.scene g
  exact h.impossible

end J2.ThreeNinetyEight
