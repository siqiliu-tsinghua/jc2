module

public import J2.ThreeSixty.ThirdPole
public import J2.SeventeenLink.Read

/-! # Descent of the third moment across the side with slope eleven thirds -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {L U V : Plane K}

namespace ThirdSide

theorem signal (h : Gap 30 2 21 60 8 U V (ramify 3 P) (ramify 3 Q))
    (hl : ∀ t : K, t ≠ 0 → (border U).rootMultiplicity t ≤ 6)
    (g : Seventeen.Marked 21 P Q f J) : False := by
  have hr := h.read_precision hl (i := 3*7) (k := 71) (j := 3) (N := 600) (W := 3*100)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide)
  rw [← ramify_y 3,← map_pow,← map_mul] at hr
  obtain ⟨B,W,hw,hb,he⟩ := hr.unramify (by decide) (by decide) (by decide)
    (by rw [g.first]; exact g.monic.pow _) (by rw [g.first,natDegree_pow,g.degree])
  obtain ⟨M,t⟩ := Marked.table g
  obtain ⟨_,_,_,a⟩ := g.site
  exact (t.nonzero a).2 (Marked.zero g t (by decide) ⟨_,_,hw,he⟩)

theorem across (h : Branch P Q H z 120 2 3 57 21 3 1 6 2 17)
    (s : PositiveSide P Q L 2 3 120 90 30 57 21 11 3 3 60 8)
    (hc : Centered P Q 2 3 90 30 90) : False := by
  obtain ⟨T,hT⟩ := hc.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hq := hT.minimal.horizontal_right hT.right
  obtain ⟨r,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hx := pow_ne_zero r hT.top_orders.1
  obtain ⟨hn,ho⟩ := pole h s hp hr (mul_ne_zero hx hT.top_orders.1)
  obtain ⟨p,ht',h₁,h₂⟩ := hT.crossing_shift (hT.only_center hc (by decide))
    (by decide : 0 < 3) rfl hr hx hn ho h.leading_left.bound h.leading_right.bound
  obtain ⟨a,e,J,ha,he,hf⟩ := Cover.face_coordinates h
  have hg := TwoFiftyTwo.seventeen_mark h (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) (hf.move ht')
  obtain ⟨u₁,u₂⟩ := PositiveSide.ramified_change a (n := 2) (E := 6) (D := 60)
    (d := 2) (B := 21) s.first.bound h.leading_left.bound rfl rfl
  obtain ⟨v₁,v₂⟩ := PositiveSide.ramified_change e (n := 3) (E := 6) (D := 60)
    (d := 2) (B := 21) s.second.bound h.leading_right.bound rfl rfl
  have h₃ := lift_shift (expand K 3 p) (z^3) u₁ u₂
  have h₄ := lift_shift (expand K 3 p) (z^3) v₁ v₂
  rw [shift] at h₃ h₄
  have hp' : (X^2*(expand K 3 p+C (z^3))).eval 0 = 0 := by simp
  obtain ⟨α,_,hα,_,hf',_⟩ := s.powers
  let A := MvPolynomial.C a*reindex (mixed ↑(11:ℕ) ↑(3:ℕ)) ↑(2*60:ℕ) 1 P
  have hb : border A = C (a*α)*(col L)^2 := by
    unfold A
    rw [map_mul,border_C,s.first.bound.border_reindex,hf']
    change _*col _ = _
    rw [map_mul,col_C,map_pow,← mul_assoc,← map_mul]
  have ha' := C_ne_zero.mpr (mul_ne_zero ha hα)
  have hx' := mul_ne_zero ha' (pow_ne_zero 2 s.col_ne)
  refine signal ⟨limits h₃ (n := 36) ?_ rfl,limits h₄ (n := 54) ?_ rfl,?_,?_,?_,?_,h₃,h₄⟩ ?_ hg
  · apply cap (i := 12)
    rw [translateY,map_mul,subst_C]
    exact (h₁.C_mul a).subst (bound_x _ _) (bound_center (by decide) _)
  · apply cap (i := 18)
    rw [translateY,map_mul,subst_C]
    exact (h₂.C_mul e).subst (bound_x _ _) (bound_center (by decide) _)
  · rw [translateY_border hp']
    exact hb.trans_ne hx'
  · rw [translateY_border hp',hb,natDegree_C_mul (mul_ne_zero ha hα),natDegree_pow,s.col_degree]
  · rw [translateY_border hp',hb,rootMultiplicity_mul hx',rootMultiplicity_C,zero_add,
      order_pow s.col_ne,s.col_zero]
  · obtain ⟨q,hqn,hj⟩ := s.minimal.keller
    refine ⟨a*e*(-(↑(3:ℤ):K)*q),by simp [ha,he,hqn],?_⟩
    rw [translateY,localJac_subst_y,localJac_scale,column_source s.first.bound s.second.bound hj]
    simp [along_dy,y,mul_assoc]
  intro w hw
  rw [translateY_border hp',hb,rootMultiplicity_mul hx',rootMultiplicity_C,zero_add,
    order_pow s.col_ne]
  exact Nat.mul_le_mul_left _ (s.col_order_le hw)

end ThirdSide

theorem thirdSeventeen (g : Routed P Q H z 2 3 90 30 57 21 3 1 6 2 17 ⟨90,15,[(⟨90,30,11,3,15⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,s⟩ := hs.head.realize
  have hh : 30 = 21+3*l := s.rise
  obtain rfl : l = 3 := by omega
  exact ThirdSide.across g.toBranch s g.centered

end J2.ThreeSixty
