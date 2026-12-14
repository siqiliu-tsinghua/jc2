module

public import J2.TwoFiftyTwo.Width
public import J2.Poles.BoxMoment
public import J2.Poles.SharpBox
public import J2.Path.Apply

/-! # The extra root of mass three at height nine -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {z : K} {r k j : ℕ}

theorem Initial.single (hh : Initial K r k j) (hj : r*3+j = 21)
    (g : Routed P Q H z r 7 27 9 24 9 3 1 3 2 k ⟨24,3,[]⟩)
    (hz : (GD.unitLeading (col H)).rootMultiplicity (z^3) = k)
    (hk : 0 < k) (hu : k < 9)
    (hl : ∀ t : K, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1) :
    ∃ U V f J, Face r 7 3 2 9 U V f J ∧ Moment.Box U (r*3) (r*9) ∧
      Moment.Box V (7*3) (7*9) ∧ f.rootMultiplicity 0 = k ∧
      ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1 := by
  obtain ⟨U,V,J,h,h₁,h₂,_,_⟩ := g.toBranch.sharp_box g.centered (by decide) rfl
    (hh.direct g.toBranch hz hk hu hl hj)
  refine ⟨_,_,_,_,h.translate (z^3),h₁.centered _,h₂.centered _,?_,?_⟩
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa)

theorem fifth_single (g : Routed P Q H z 2 7 27 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩)
    (hz : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 4)
    (hl : ∀ t : K, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1) : False := by
  obtain ⟨U,V,f,J,h,h₁,h₂,h₀,hs⟩ :=
    initial_four.single rfl g hz (by decide) (by decide) hl
  have hv := h.single_box h₁ h₂ h₀ (by decide) (by decide) hs
    (by decide : 0 < 2) (by decide) (l := 1) rfl (d := 9) rfl (j := 1) (by decide)
    (by decide) (i := 10) (by decide) (N := 200) (by decide) (by decide)
  exact TwoThirtyOne.fourth_test h h₀ (by simpa only [pow_one] using hv)

theorem sixth (g : Routed P Q H z 3 7 27 9 24 9 3 1 3 2 5 ⟨24,3,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h,h₁,h₂,h₀,hs⟩ :=
    initial_five.single rfl g hz (by decide) (by decide) hl
  have hv := h.single_box h₁ h₂ h₀ (by decide) (by decide) hs
    (by decide : 0 < 2) (by decide) (l := 1) rfl (d := 3) rfl (j := 1) (by decide)
    (by decide) (i := 4) (by decide) (N := 200) (by decide) (by decide)
  exact TwoThirtyOne.fifth_test h h₀ (by simpa only [pow_one] using hv)

end J2.TwoFiftyTwo
