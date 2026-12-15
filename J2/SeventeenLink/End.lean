module

public import J2.SeventeenLink.Moments
public import J2.Path.Column

/-! # The seventeenfold point behind the side of slope five -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W : Plane K} {z a e w J : K} {A B f p : K[X]}
    {n m i j l k : ℕ}

theorem twentieth (g : Routed P Q H z 2 3 72 24 57 21 3 1 6 2 17
    ⟨72,12,[(⟨72,24,5,1,12⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,s⟩ := hs.head.realize
  have hh : 24 = 21+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 2 3 96 72 24 57 21 5 1 3 48 4 at s
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  have hp : Top (axis 1) P 48 := hT.minimal.horizontal hT.left
  have hq : Top (axis 1) Q 72 := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hd := hT.top_orders.1
  have hx := pow_ne_zero n hd
  obtain ⟨hn,hord⟩ := link g.toBranch s hp hr (mul_ne_zero hx hd)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center g.centered (by decide))
    (by decide : 0 < 3) rfl hr hx hn hord g.leading_left.bound g.leading_right.bound
  obtain ⟨a,e,J,ha,he,hf⟩ := Cover.face_coordinates g.toBranch
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) (hf.move ht)
  have hu := s.first.bound
  have hv := s.second.bound
  rw [Nat.cast_one] at hu hv
  obtain ⟨u,u'⟩ := hu.parent_gap a (m := 42) (d := 2) g.leading_left.bound rfl rfl
  obtain ⟨v,v'⟩ := hv.parent_gap e (m := 63) (d := 2) g.leading_right.bound rfl rfl
  have h₃ := lift_shift p (z^3) u u'
  have h₄ := lift_shift p (z^3) v v'
  obtain ⟨_,_,_,_,_,hsrc,_⟩ := s.expansion hp hr ha he (e := 53) rfl (N := 400) (by decide)
  obtain ⟨α,_,hα,_,hf',_⟩ := s.powers
  rw [Nat.cast_one] at hf'
  obtain ⟨hn₀,hd₀,hz₀⟩ := hu.column_base s.col_ne s.col_degree s.col_zero hα hf'
  unfold columnAt at hn₀ hd₀
  have hc : (X^2*(p+C (z^3))).eval 0 = 0 := by simp
  have hd' := mul_ne_zero (C_ne_zero.mpr ha) hn₀
  refine Pair.impossible ⟨limits h₃ (n := 12) ?_ rfl,limits h₄ (n := 18) ?_ rfl,?_,?_,?_,translated hsrc _,h₃,h₄⟩ hm
  · rw [translateY,map_mul,subst_C]
    exact (h₁.C_mul a).subst (bound_x _ _) (bound_center (by decide) _)
  · rw [translateY,map_mul,subst_C]
    exact (h₂.C_mul e).subst (bound_x _ _) (bound_center (by decide) _)
  · rw [translateY_border hc,map_mul,border_C]
    exact hd'
  · rw [translateY_border hc,map_mul,border_C,natDegree_C_mul ha]
    exact hd₀
  rw [translateY_border hc,map_mul,border_C,rootMultiplicity_mul hd',rootMultiplicity_C,zero_add]
  exact hz₀

end J2.SeventeenLink
