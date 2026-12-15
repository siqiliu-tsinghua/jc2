module

public import J2.FivePairs.Reduction
public import J2.Good.Blowup
public import J2.GD.Jet.Resonance

/-! # A second dilation separating the four missing roots at infinity -/

@[expose] public section
noncomputable section
namespace J2.FivePairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l p q : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z r : K}
  {i j k m n : ℕ}

/-- At the further scale the scalar multiplying the original polynomial
may vanish. Its coupling with the fourth coefficient is homogeneous. -/
def Projective (f g : K[X]) (r : K) : Prop :=
  ∃ (E : K[X]) (v : K), E.natDegree ≤ 4 ∧ (v ≠ 0 ∨ E ≠ 0) ∧ f ∣ C v*g-E^3 ∧
    E.coeff 4^3+3*v*g.coeff 12*r = 0

theorem Compatible.renorm (h : Compatible f g r) (ha : a ≠ 0) (hb : b ≠ 0) :
    Compatible (C a*f) (C b*g) r := by
  obtain ⟨E,v,hE,hv,hd,ht⟩ := h
  refine ⟨E,v/b,hE,div_ne_zero hv hb,?_,?_⟩
  · obtain ⟨D,hD⟩ := hd
    refine ⟨C a⁻¹*D,?_⟩
    rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hb,hD,mul_mul_mul_comm (C a),
      ← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  rw [coeff_C_mul]
  field_simp
  linear_combination ht

theorem Compatible.specialize [IsAlgClosed K] (h : Compatible f g r) {s : ResidueField A} (hr : Red A r s)
    (hf : RedPoly A f F) (hg : RedPoly A g G) (hn : F ≠ 0) : Projective F G s := by
  obtain ⟨E,v,hE,hv,hd,ht⟩ := h
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 3)
  have hn' : w ≠ 0 := fun h => hv (by rw [← hw,h,zero_pow (by decide)])
  obtain ⟨d,e,P,Q,_,he,hp,hq,hs⟩ := weighted_pair A hn' E 0
  have hz : Q = 0 := by simpa using hq.eq (Red.zero A).const (by simp)
  refine ⟨P,e^3,hp.degree ((natDegree_C_mul_le ..).trans hE),?_,?_,?_⟩
  · rcases hs with hu|hu|hu
    · exact .inl (pow_ne_zero _ hu)
    · exact .inr hu
    contradiction
  · apply hf.dvd_of_ne (((he.pow 3).const.mul hg).sub (hp.pow 3)) hn
    rw [mul_pow,hw,map_mul,mul_assoc,mul_pow,← map_pow,← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  exact (((hp.coeff 4).pow 3).add ((((Red.ofNat A 3).mul (he.pow 3)).mul (hg.coeff 12)).mul hr)).of_eq_zero
    (by rw [coeff_C_mul,mul_pow,mul_pow,hw]; linear_combination d^3*ht)

theorem far_zero (hf : RedPoly A f F) (hp : RedPoly A (C a*Good.dilate d⁻¹ f) G)
    (hd : Red A d 0) (hn : d ≠ 0) (hm : F.natDegree = m) : X^m ∣ G := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have hu : F.coeff m ≠ 0 := by
    rw [← hm,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (hm.trans_gt (Nat.zero_le i |>.trans_lt hi))
  have ht := (hp.coeff m).mul ((hd.pow (m-i)).mul (hf.coeff i))
  rw [zero_pow (by omega),zero_mul,mul_zero] at ht
  apply (mul_eq_zero.mp (((hp.coeff i).mul (hf.coeff m)).eq ht ?_)).resolve_right hu
  rw [coeff_C_mul,coeff_C_mul,coeff_dilate,coeff_dilate,
    show d⁻¹^m = d⁻¹^i*d⁻¹^(m-i) by rw [← pow_add,Nat.add_sub_of_le hi.le],inv_pow d (m-i)]
  field_simp

structure Frame (f g : K[X]) (r : K) : Prop where
  top : f.coeff 5 = 1
  df : f.natDegree = 5
  lower : ∃ i < 5, f.coeff i ≠ 0
  dg : g.natDegree ≤ 12
  gn : g ≠ 0
  first : X ∣ f
  second : X^10 ∣ g
  cube : Projective f g r
  angle : Quartic r
  source : ∃ c : K, theta 3 2 f g = C c*X^17

theorem Model.frame [IsAlgClosed K] [CharZero K] [CharP (ResidueField A) 17] (h : Model f g r) :
    ∃ p q : Polynomial (ResidueField A), ∃ s, Frame p q s := by
  let _ := Good.closed_residue A
  obtain ⟨p,q,P,Q,L,h',hf,hg,hs⟩ := h.reduce A
  obtain ⟨df,dg⟩ := hs.degrees
  obtain ⟨s,hr,hq⟩ := h.angle.reduce A
  obtain ⟨d,U,hu⟩ := scaled A h'.df (by
    intro he
    have hv := h'.f0
    rw [he] at hv
    simp at hv)
  have hU := ne_zero_of_natDegree_gt (hu.degree.trans_gt (by decide : 0 < 5))
  have hd := hu.far hf (by omega) (Good.ne_zero hs.f0)
  have hm := h'.scale (inv_ne_zero hu.nd)
  obtain ⟨b,V,hb,hv,hV⟩ := RedPoly.primitive A (Good.ne_zero hm.g0)
  have ha := mul_ne_zero (inv_ne_zero hu.lead) (pow_ne_zero 5 hu.nd)
  obtain ⟨i,hi,hx⟩ := hu.lower
  refine ⟨_,_,s,hu.top,hu.degree,⟨i,hi,hx.trans_ne one_ne_zero⟩,
    hv.degree ((natDegree_C_mul_le ..).trans hm.dg.le),hV,
    by simpa using far_zero hf hu.red hd hu.nd df,
    far_zero hg hv hd hu.nd dg,(hm.cube.renorm ha hb).specialize hr hu.red hv hU,hq,?_⟩
  obtain ⟨c,_,hc⟩ := hm.source
  let a := (p.coeff 5)⁻¹*d^5
  have ht : theta 3 2 (C a*Good.dilate d⁻¹ p) (C b*Good.dilate d⁻¹ q) =
      C (a*b*c)*X^17 := by
    rw [theta_left_scale,theta_scale,hc]
    simp only [map_mul,mul_assoc]
  obtain ⟨v,_,he⟩ := ((RedPoly.var A).pow 17).proportional (hu.red.theta hv 3 2)
    (pow_ne_zero _ X_ne_zero) ht
  exact ⟨_,he⟩

end J2.FivePairs
