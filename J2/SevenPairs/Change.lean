module

public import J2.SevenPairs.Reduction

/-! # Simultaneous change of variable and reduction of the bracket and interpolation data -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

def cross (f g : K[X]) := 3*derivative f*g-2*f*derivative g

def Projective (f g : K[X]) : Prop :=
  ∃ (E : K[X]) (v : K), E.natDegree ≤ 3 ∧ (v ≠ 0 ∨ E ≠ 0) ∧ f ∣ C v*g-E^3

theorem Compatible.transform (h : Compatible f g) (p : K[X]) (hp : p.natDegree ≤ 1)
    (ha : a ≠ 0) (hb : b ≠ 0) : Compatible (C a*f.comp p) (C b*g.comp p) := by
  obtain ⟨E,v,hE,hv,hd⟩ := h
  refine ⟨E.comp p,v/b,?_,div_ne_zero hv hb,?_⟩
  · rw [natDegree_comp]; exact (Nat.mul_le_mul hE hp).trans (by decide)
  obtain ⟨W,hW⟩ := hd
  refine ⟨C a⁻¹*W.comp p,?_⟩
  have hc := congrArg (fun q : K[X] => q.comp p) hW
  simp only [sub_comp,mul_comp,C_comp,pow_comp] at hc
  rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hb,hc,mul_mul_mul_comm (C a),← map_mul,
    mul_inv_cancel₀ ha,map_one,one_mul]

theorem Projective.transform (h : Projective f g) (p : K[X]) (hp : p.natDegree = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) : Projective (C a*f.comp p) (C b*g.comp p) := by
  obtain ⟨E,v,hE,hv,W,hW⟩ := h
  refine ⟨E.comp p,v/b,by rwa [natDegree_comp,hp,mul_one],?_,C a⁻¹*W.comp p,?_⟩
  · rcases hv with hv|hv
    · exact Or.inl (div_ne_zero hv hb)
    right
    intro h
    have hh := natDegree_comp (p := E) (q := p)
    rw [h,natDegree_zero,hp,mul_one] at hh
    rw [eq_C_of_natDegree_eq_zero hh.symm,C_comp] at h
    exact hv ((eq_C_of_natDegree_eq_zero hh.symm).trans h)
  have hc := congrArg (fun q : K[X] => q.comp p) hW
  simp only [sub_comp,mul_comp,C_comp,pow_comp] at hc
  rw [← mul_assoc,← map_mul,div_mul_cancel₀ _ hb,hc,mul_mul_mul_comm (C a),← map_mul,
    mul_inv_cancel₀ ha,map_one,one_mul]

theorem Compatible.specialize [IsAlgClosed K] (h : Compatible f g)
    (hf : RedPoly A f F) (hg : RedPoly A g G) (hn : F ≠ 0) : Projective F G := by
  obtain ⟨E,v,hE,hv,hd⟩ := h
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq v (by decide : 0 < 3)
  have hn' : w ≠ 0 := fun h => hv (by rw [← hw,h,zero_pow (by decide)])
  obtain ⟨d,e,P,Q,_,he,hp,hq,hs⟩ := weighted_pair A hn' E 0
  have hz : Q = 0 := by simpa using hq.eq (Red.zero A).const (by simp)
  refine ⟨P,e^3,hp.degree ((natDegree_C_mul_le ..).trans hE),?_,?_⟩
  · rcases hs with hu|hu|hu
    · exact .inl (pow_ne_zero _ hu)
    · exact .inr hu
    contradiction
  apply hf.dvd_of_ne (((he.pow 3).const.mul hg).sub (hp.pow 3)) hn
  rw [mul_pow,hw,map_mul,mul_assoc,mul_pow,← map_pow,← mul_sub]
  exact dvd_mul_of_dvd_right hd _

theorem cross_change (f g : K[X]) (p : K[X]) (a b : K) :
    cross (C a*f.comp p) (C b*g.comp p) = C (a*b)*derivative p*(cross f g).comp p := by
  simp only [cross,derivative_C_mul,derivative_comp,map_mul,sub_comp,mul_comp,ofNat_comp]
  ring

theorem Model.change (h : Model f g) (a b : K) (p : K[X]) (hd : derivative p = C d) :
    ∃ u : K, cross (C a*f.comp p) (C b*g.comp p) = C u*p^16 := by
  obtain ⟨u,_,he⟩ := h.source
  rw [theta_eq,show 17 = 16+1 by decide,pow_succ',mul_left_comm (C u)] at he
  have ht : cross f g = C u*X^16 := by
    unfold cross
    push_cast at he
    linear_combination mul_left_cancel₀ X_ne_zero he
  refine ⟨a*b*d*u,?_⟩
  rw [cross_change,hd,ht,mul_comp,C_comp,pow_comp,X_comp,map_mul,map_mul,← mul_assoc]
  simp only [map_mul]

theorem red_cross (hf : RedPoly A f F) (hg : RedPoly A g G) : RedPoly A (cross f g) (cross F G) :=
  (((RedPoly.ofNat A 3).mul hf.deriv).mul hg).sub (((RedPoly.ofNat A 2).mul hf).mul hg.deriv)

theorem reframe [IsAlgClosed K] (h : Model f g) (hp : p.natDegree ≤ 1) (hd : derivative p = C d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : RedPoly A (C a*f.comp p) F)
    (hg : RedPoly A (C b*g.comp p) G) (hn : F ≠ 0) (hu : RedPoly A (C u*p) L)
    (hu' : u ≠ 0) (hl : L ≠ 0) :
    Projective F G ∧ ∃ c, cross F G = C c*L^16 := by
  obtain ⟨t,ht⟩ := h.change a b p hd
  have he : cross (C a*f.comp p) (C b*g.comp p) = C (t/u^16)*(C u*p)^16 := by
    rw [ht,mul_pow,← mul_assoc,← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ hu')]
  obtain ⟨c,_,hc⟩ := (hu.pow 16).proportional (red_cross hf hg) (pow_ne_zero _ hl) he
  exact ⟨(h.cube.transform p hp ha hb).specialize hf hg hn,_,hc⟩

end J2.SevenPairs
