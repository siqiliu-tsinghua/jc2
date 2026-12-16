module

public import J2.EightLight.End
public import J2.TwoFiftyTwo.Links

/-! # The pair of eightfold points on the side of slope four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem light (g : Routed P Q H z 2 3 81 27 69 24 3 1 3 2 8
    ⟨81,9,[(⟨81,27,4,1,9⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 24+1*l := s.rise
  obtain rfl : l = 3 := by omega
  obtain ⟨hz,ho,he⟩ := EightLight.positions g.toBranch
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have ht : Top (axis 1) P (↑(2*27:ℕ)) := hT.minimal.horizontal hT.left
  have hs : Top (axis 1) Q (↑(3*27:ℕ)) := hT.minimal.horizontal_right hT.right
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

end J2.ThreeTwentyNine
