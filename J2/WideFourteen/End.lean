module

public import J2.WideFourteen.Input
public import J2.WideFourteen.Width
public import J2.Fourteen.End

/-! # Exclusion of the fourteenfold corner with a threefold outer root -/

@[expose] public section
noncomputable section
namespace J2.WideFourteen
open Polynomial Residue Poles
open scoped Classical

open Fourteen Moment
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V A B R W H T G L Z : Plane K} {z b v J : K} {f F : K[X]} {i j m n k : ℕ}

theorem exclude (g : Routed P Q H z 4 5 54 18 42 15 3 1 3 2 14 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨U,V,F,J,b,t,hp,hq,hb,he⟩ := input g
  exact (widen t hp hq hb he).exclude

end J2.WideFourteen
