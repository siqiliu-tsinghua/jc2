module

public import J2.EightLight.End
public import J2.TwoFiftyTwo.Links
public import J2.ThreeNineteen.Sites
public import J2.ThreeSixty.Table
public import J2.Residue.AtFace

/-! # Two ways to reach two heavy sites at height twenty-four -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem track75 (g : Routed P Q H z 2 3 90 30 69 24 3 1 3 2 8
    ⟨90,6,[(⟨90,30,7,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 24+2*l := s.rise
  obtain rfl : l = 3 := by omega
  obtain ⟨hz,ho,he⟩ := EightLight.positions g.toBranch
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht : Top (axis 1) P (↑(2*30:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*30:ℕ)) := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  have hh' := s.third_order g.toBranch (d := 1) (by decide) rfl rfl
    (SideVanish.light (l := 3) (by decide)) (by decide) (by decide) (by decide)
    (q := 30) (by decide)
    (fun f _ _ t _ hi => Eightfold.earlier_of_orders f (by decide) ho t hi)
    (by
      intro U V J w f hv hw
      obtain ⟨B,W,hv',hb,rfl⟩ := hw.unramify hv (by decide) (by decide)
        (by rw [f.first]; exact f.monic.pow _) (by rw [f.first,natDegree_pow,f.degree])
      exact EightLight.third f hv' hb hz ho he)
    ht hr (mul_ne_zero ha hne) (fun _ => s.col_order_le)
  obtain ⟨p,ht',h₁,h₂⟩ := hT.crossing_shift (hT.only_center g.centered (by decide))
    (by decide : 0 < 3) rfl hr ha hh'.1 hh'.2
    g.toBranch.leading_left.bound g.toBranch.leading_right.bound
  obtain ⟨a,e,J,_,_,hf⟩ := Cover.face_coordinates g.toBranch
  apply EightLight.box (hf.move ht') hz ho he
  · rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul e

theorem track72 (g : Routed P Q H z 2 3 96 24 69 24 3 1 3 2 8
    ⟨69,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hc := h.no_second g.centered (lo := 360) (hi := 360)
    (by decide) (by decide) (by rw [Sieve.to360]; decide +kernel)
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have ha := pow_ne_zero n h.top_orders.1
  obtain ⟨hz,ho,he⟩ := EightLight.positions g.toBranch
  obtain ⟨U,V,T,W,J,hf,hw,hT,hx⟩ :=
    g.toBranch.face_piece hp (by decide) (e := 6) rfl (N := 30) (by decide) hr
  have h₁ : X^3 ∣ slice W (2*24-1) := X_pow_dvd_iff.mpr fun i hi => by
    rw [slice_coeff]
    exact Eightfold.earlier_of_orders hf (by decide) ho hw hi
  have h₂ : (slice W (2*24-1)).coeff 3 ≠ 0 := by
    rw [slice_coeff]
    exact EightLight.third hf hw hT hz ho he
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) (mul_ne_zero ha h.top_orders.1)
    (by decide : 3 < 30) h₁ h₂
  exact h.single_strict hc hr ha h₃ (by omega) (by decide : 0 < 3) (by decide)

end J2.Eight360
