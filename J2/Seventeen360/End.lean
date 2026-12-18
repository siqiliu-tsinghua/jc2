module

public import J2.Seventeen360.Powers
public import J2.TwoFiftyTwo.Seventeen.Close

/-! # A seventeenfold column at height thirty with a horizontal complement of mass six -/

@[expose] public section
noncomputable section
namespace J2.Seventeen360
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

omit [IsAlgClosed K] in
private theorem impossible {d b t : ℕ} {D B G : K[X]} (h : TallSeventeen.Reduced d b t D B G)
    (hw : 2*d+b = 13) (hs : d+b+t = 9) : False := by
  have hd : d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hd with rfl|rfl|rfl
  · exact impossible4 (by convert h using 1 <;> omega)
  · exact impossible5 (by convert h using 1 <;> omega)
  exact impossible6 (by convert h using 1 <;> omega)

theorem exclude (g : Routed P Q H z 2 3 90 30 84 30 3 1 6 2 17 ⟨84,3,[]⟩) : False := by
  obtain ⟨U,V,F,J,h⟩ := TwoFiftyTwo.marked_input g (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) rfl (by decide)
  obtain ⟨M,f,v,u,t,a,h₂,h₁,h₄⟩ := h.flat (by decide +kernel)
  obtain ⟨B,b⟩ := LongSeventeen.tail h.toMarked
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff h.toMarked b a t h₂ h₁ h₄
  obtain ⟨D,L,G,_,_,hd,hl,hm,hs,hB,he,_⟩ := LongSeventeen.split_clock h.toMarked b
  rw [hB] at hv hw
  exact impossible (TallSeventeen.normalize hd hl he hv hw) hm (by omega)

end J2.Seventeen360
