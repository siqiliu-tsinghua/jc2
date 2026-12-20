module

public import J2.ThreeNinetyEight.Table
public import J2.Seventeen378.End
public import J2.TwoFiftyTwo.Seventeen.Close

/-! # A seventeenfold column with horizontal complement of mass six at height 33 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track44_45 (g : Routed P Q H z 2 3 99 33 93 33 3 1 6 2 17 ⟨93,3,[]⟩) : False := by
  obtain ⟨U,V,F,J,h⟩ := TwoFiftyTwo.marked_input g (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) rfl (by decide)
  obtain ⟨M,f,v,u,t,a,h₂,h₁,h₄⟩ := h.flat (by decide +kernel)
  obtain ⟨B,b⟩ := LongSeventeen.tail h.toMarked
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff h.toMarked b a t h₂ h₁ h₄
  obtain ⟨D,L,G,_,_,hd,hl,hm,hs,hB,he,_⟩ := LongSeventeen.split_clock h.toMarked b
  rw [hB] at hv hw
  exact Seventeen378.impossible (TallSeventeen.normalize hd hl he hv hw) hm (by omega)

end J2.ThreeNinetyEight
