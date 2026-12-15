module

public import J2.ElevenLink.Frame
public import J2.Path.Apply
public import J2.TwoForty.InnerEleven
public import J2.TwoForty.Twelfth

/-! # Vanishing of the fourth coefficient of the cubic moment at height fifteen -/

@[expose] public section
noncomputable section
namespace J2.ElevenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R L : Plane K} {f g : Polynomial K} {z J w : K}
    {M B v u c i j l m n : ℕ}

open Moment OneSixtyFive.Seven

namespace Frame
variable (h : Frame 15 1 P Q f J)
include h

private theorem zero (a : Trapezoid T 1 4 20)
    (hd : x K^5 ∣ y K^5*Q-P*T) : entry T 4 1 = 0 := by
  have hp : (border P).coeff 45 = 1 := by
    rw [h.first,← show (f^3).natDegree = 45 by rw [natDegree_pow,h.degree]]
    exact (h.monic.pow _).coeff_natDegree
  let U := Moment.tilt 1 9 45 P
  let V := Moment.tilt 1 12 60 Q
  have hh := h.p.tilt_eqn h.q h.equation (j := 1) (by decide)
  change localJac 54 72 U V = MvPolynomial.C (-J)*x K^123*y K^1 at hh
  rw [pow_one] at hh
  have hj : Order U V 54 72 3 := by
    refine ⟨MvPolynomial.C (-J)*y K,?_⟩
    change localJac 54 72 U V = x K^123 * _
    rw [hh]; ring
  have hj' : Power U V 54 72 3 := by simpa only [pow_one,mul_one] using hj.power 1
  have hA := tilt_mark h.p h.q a (by decide) rfl rfl hd
  have hv := hA.zero_unit (i := 23) (by decide) (h.p.top hp) hj' (by decide) (by decide)
  rw [slice_coeff,a.read (i := 4) (j := 1) rfl rfl] at hv
  exact hv

theorem moment : Value P (y K^3*Q) 33 40 4 0 := by
  have ht := TwoForty.ElevenFace.tie h.toFace h.mark.root
  have hp : (border P).Monic := by rw [h.first]; exact h.monic.pow _
  have hd : (border P).natDegree = 45 := by rw [h.first,natDegree_pow,h.degree]
  obtain ⟨U,u,U',m⟩ := preparation hp hd (by decide) (by decide : 0 < 300)
  have hP : (border P).rootMultiplicity 0 = 33 := by
    rw [h.first,order_pow h.monic.ne_zero,h.mark.root]
  have h₁ : Bound (inward 1 4) (y K^5*Q) (-49) :=
    (((bound_y _ _).pow _).mul ht.second).mono (by decide)
  have ha : Quiet U (u*(y K^5*Q)) 45 5 := by
    apply m.quiet (r := 49) (by decide) hP (by decide : 0 < 1) (by decide : 0 < 4)
      ht.first h₁ (h.source.multiple _)
    · intro i hi z hz hl
      rw [h.first,order_pow h.monic.ne_zero,show f.rootMultiplicity z = 1 by
        rw [h.first,order_pow h.monic.ne_zero] at hl
        have := h.mark.simple _ hz
        omega]
      omega
    · intro i hi; omega
    · decide
  obtain ⟨A,hAx,hA⟩ := m.clear (by decide) (by decide) ha
  have hy : Bound (dir (-1) 1) (y K^5) 5 := ((bound_y _ _).pow _).mono (by decide)
  have hh : (border P).coeff 45 = 1 := hd ▸ hp.coeff_natDegree
  have t : Trapezoid A 1 4 20 := ⟨hAx,Moment.bound h.p.right (hy.mul h.q.right)
    (k := 45) (by rw [wt_dir,idx_left,idx_right]; decide) (hh.trans_ne one_ne_zero) hAx hA⟩
  have hm : Prepared P U u U' 45 40 :=
    ⟨m.monic,m.fiber,m.constant,(pow_dvd_pow _ (by decide : 40 ≤ 300)).trans m.unit,
      (pow_dvd_pow _ (by decide : 40 ≤ 300)).trans m.repr⟩
  obtain ⟨B,R,hw,hb⟩ := Residue.prepared hp hd (by decide) (by decide : 0 < 40) (y K^3*Q)
  have hc := hm.compare (k := 1) (Q := y K^3*Q) (by decide) (l := 5) (by decide)
    (by rwa [← mul_assoc (y K^_),← pow_add]) (Z := A) (by rwa [← mul_assoc (y K^_),← pow_add])
    (i := 4) (by decide) (show AtIndex P (y K^3*Q) 45 40 4 (entry R 4 44) from ⟨_,_,hw,rfl⟩)
  have hv := hw.select_power (show (border B).rootMultiplicity 0 = 33 by rw [hb,hP]) (by decide)
    (by decide) (i := 4) (by decide) (h.source.multiple (y K^3)) (by
      intro z hz _
      rw [hb,h.first,order_pow h.monic.ne_zero]
      have := h.mark.simple z hz
      norm_num
      omega)
  have he : entry R 4 (45-1) = 0 := hc.symm.trans (h.zero t hA)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv

end Frame

theorem eleventh (g : Routed P Q H z 3 4 54 18 42 15 3 1 3 2 11
    ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 15+1*l := s.rise
  have hl : l = 3 := by omega
  subst l
  change PositiveSide P Q L 3 4 72 54 18 42 15 4 1 3 18 3 at s
  obtain ⟨hz,hs⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,f,J,h⟩ := frame g.toBranch s g.centered rfl rfl (by decide) ⟨by decide,hz,hs⟩
  exact TwoForty.ElevenFace.impossible h.toFace h.mark.root (by decide) (by decide)
    h.mark.simple h.moment

end J2.ElevenLink
