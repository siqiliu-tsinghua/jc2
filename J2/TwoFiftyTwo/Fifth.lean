module

public import J2.TwoFiftyTwo.Single
public import J2.TwoFiftyTwo.Pair.Ordinary
public import J2.TwoFiftyTwo.Pair.Rows

/-! # Closing the height-nine branch with either one or two quartic roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {A : Polynomial K} {z w : K}

theorem twin_order (g : Branch P Q H z 36 2 7 24 9 3 1 3 2 4)
    (hn : w ≠ z^3) (hw : (GD.unitLeading (col H)).rootMultiplicity w = 4)
    (hp : Top (axis 1) P 18) (hr : Fraction P Q 18 A R) (hd : A*slice P 18 ≠ 0) :
    slice R 17 ≠ 0 ∧ (A*slice P 18).rootMultiplicity 0 ≤ (slice R 17).rootMultiplicity 0+3 := by
  obtain ⟨hz,hs⟩ := TwoThirtyOne.Twin.masses g
  obtain ⟨U,V,T,W,J,hf,hW,ht,hx⟩ :=
    g.face_piece hp (by decide) (e := 18) rfl (N := 200) (by decide) hr
  have h₁ : X^15 ∣ slice W 17 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact ordinary_early hf hW hs hi
  have h₂ : (slice W 17).coeff 15 ≠ 0 := by
    rw [slice_coeff]
    exact ordinary_direct hf hz hw hn hW ht
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 15 < 200) h₁ h₂
  exact ⟨h₃,by norm_num at h₄; omega⟩

theorem fifth (g : Routed P Q H z 2 7 27 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩) : False := by
  obtain ⟨hz,hs⟩ := TwoThirtyOne.Twin.masses g.toBranch
  by_cases hl : ∀ t, t ≠ z^3 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1
  · exact fifth_single g hz hl
  push Not at hl
  obtain ⟨w,hn,hm⟩ := hl
  have hw := (hs w).resolve_left (by omega)
  obtain ⟨U,V,J,h,h₁,h₂,_,_⟩ := g.toBranch.sharp_box g.centered (by decide) rfl
    (twin_order g.toBranch hn hw)
  obtain ⟨F,j,hq⟩ := normalize h hz hw hn
  have hp := h₁.centered (z^3)
  have hr := h₂.centered (z^3)
  exact Bounded.impossible ⟨hq,⟨hp.left.dilate _ _ _,hp.right.dilate _ _ _⟩,
    ⟨hr.left.dilate _ _ _,hr.right.dilate _ _ _⟩⟩

end J2.TwoFiftyTwo
