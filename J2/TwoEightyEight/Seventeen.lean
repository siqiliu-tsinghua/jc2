module

public import J2.TwoFiftyTwo.Seventeen.Close
public import J2.LongSeventeen.Flat

/-! # Two horizontal patterns at the seventeenfold root of height twenty-four -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem seventeen (g : Routed P Q H z 2 3 72 24 66 24 3 1 6 2 17
    ⟨66,3,[]⟩) : False := by
  obtain ⟨U,V,F,L,h⟩ := TwoFiftyTwo.marked_input g (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) rfl (by decide)
  obtain ⟨M,f,v,u,t,a,h₂,h₁,h₄⟩ := h.flat (by decide +kernel)
  exact LongSeventeen.exclude_zero h.toMarked a h.double t h₂ h₁ h₄

end J2.TwoEightyEight
