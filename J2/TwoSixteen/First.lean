module

public import J2.TwoSixteen.Table
public import J2.Eightfold.Screen

/-! # The two eightfold centres and five light places at degree 216 -/

@[expose] public section
namespace J2.TwoSixteen
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem first (h : Normal P Q 2 3 63 9) : False := by
  apply nine_excludes h (lo := 216) (hi := 219)
  rw [remaining,to219]
  decide +kernel

end J2.TwoSixteen
