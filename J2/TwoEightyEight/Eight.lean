module

public import J2.TwoFiftyTwo.Links
public import J2.EightLight.End

/-! # Three sharp octuple tracks above the horizontal row of length 72 -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

open Eightfold

theorem tenth (g : Routed P Q H z 2 3 72 24 42 15 3 1 3 2 8
    ⟨72,24,[(⟨72,24,10,3,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 15+3*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem fifteenth (g : Routed P Q H z 2 3 72 24 51 18 3 1 3 2 8
    ⟨72,24,[(⟨72,24,7,2,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 18+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem twentyThird (g : Routed P Q H z 2 3 72 24 60 21 3 1 3 2 8
    ⟨72,24,[(⟨72,24,4,1,24⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 21+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide)) (by decide) (by decide) (by decide) (by decide)
    rfl (mark g.toBranch (by decide) (by decide) (by decide +kernel))

open Poles

/-- The order estimate up to (but excluding) the third coefficient is
independent of how many octuple centres lie on the face. -/
theorem before_three {i B : ℕ} (h : Face 2 3 3 2 B P Q f J) (hb : 0 < B)
    (ho : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 8)
    (hw : Piece P Q T R (2*B) 30) (hi : i < 3) : entry R i (2*B-1) = 0 := by
  have hm : 0 < 2*B := by omega
  by_contra hn
  obtain ⟨z,k,U,V,hk,_,hz,hv,hu,he⟩ := hw.pole hm (by omega : i < 30) hn
  rw [h.first,order_pow h.monic.ne_zero] at hz
  rcases ho z with hl|hl
  · have ht := hv.weight hk hu (by omega : i+2*6 < 30) he (h.source.centered z) (by omega)
    norm_num at ht
    have := mul_nonpos_of_nonpos_of_nonneg (show (6:ℤ)+i-9 ≤ 0 by omega) (Int.natCast_nonneg k)
    omega
  rw [hl] at hz
  subst k
  have t := tie (h.chart hl (by decide))
  have hh := hv.zoom (by decide) hu (by decide : 0 < 1) (by decide : 0 < 3)
    t.first (by decide : 1*(2*8)+30 ≤ 3*30)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hh
  obtain ⟨S,_,hS⟩ := Piece.unpad (n := 24) (N := 6) hh
  apply he
  rw [← entry_zoom 1 (by decide : 0 < 3),hS,entry_x_pow_mul (by omega)]

theorem twentySeventh (h : Branch P Q H z 96 2 3 69 24 3 1 3 2 8)
    (t : Centered P Q 2 3 72 24 69) : False := by
  obtain ⟨hz,ho,ht⟩ := EightLight.positions h
  obtain ⟨T,g⟩ := t.toNormal.horizontal_data
  have hp : Top (axis 1) P 48 := g.minimal.horizontal g.left
  have hq : Top (axis 1) Q 72 := g.minimal.horizontal_right g.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n g.top_orders.1
  have hd := mul_ne_zero ha g.top_orders.1
  obtain ⟨U,V,T,W,J,hf,hw,hT,hx⟩ :=
    h.face_piece hp (by decide) (e := 6) rfl (N := 30) (by decide) hr
  have h₁ : X^3 ∣ slice W 47 := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact before_three hf (by decide) ho hw hi
  have h₂ : (slice W 47).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact EightLight.third hf hw hT hz ho ht
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 3 < 30) h₁ h₂
  obtain ⟨u,hu,h₅,h₆⟩ := g.crossing_shift (g.only_center t (by decide)) (by decide : 0 < 3)
    rfl hr ha h₃ (by omega) h.leading_left.bound h.leading_right.bound
  obtain ⟨a,b,J,_,_,hg⟩ := Cover.face_coordinates h
  apply EightLight.box (hg.move hu) hz ho ht
  · rw [translateY,map_mul,subst_C]
    exact h₅.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₆.C_mul b

end J2.TwoEightyEight
