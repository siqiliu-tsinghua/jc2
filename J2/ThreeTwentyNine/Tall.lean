module

public import J2.TwoFiftyTwo.Seventeen.Close
public import J2.TallSeventeen.End

/-! # Both horizontal complements of mass six at height twenty-seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem tall (g : Routed P Q H z 2 3 81 27 75 27 3 1 6 2 17 ⟨75,3,[]⟩) : False := by
  obtain ⟨U,V,F,J,h⟩ := TwoFiftyTwo.marked_input g (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) rfl (by decide)
  obtain ⟨M,f,v,u,t,a,h₂,h₁,h₄⟩ := h.flat (by decide +kernel)
  obtain ⟨B,b⟩ := LongSeventeen.tail h.toMarked
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff h.toMarked b a t h₂ h₁ h₄
  obtain ⟨D,L,G,_,_,hd,hl,hm,hs,hB,he,_⟩ := LongSeventeen.split_clock h.toMarked b
  rw [hB] at hv hw
  exact (TallSeventeen.normalize hd hl he hv hw).impossible hm (by omega)

end J2.ThreeTwentyNine
