module

public import J2.Five399.Eliminate

/-! # The quadratic moment contradicts the orbit equation -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]

theorem exclude (ho : Orbits f l 4 1) (hm : l.Monic) (hd : l.natDegree = 12)
    (hc : Clock 3 7 f W 1) (he : l = pair a b^5*pair c d)
    (ha : (pair c d).eval a ≠ 0) (hb : (pair c d).eval b ≠ 0) (hne : b ≠ a)
    (hv : a*b ≠ 0) (hx : a^2*(pair c d).eval a+b^2*(pair c d).eval b = 0) : False := by
  obtain ⟨T,ht,htd,hj⟩ := orbit_jet hc ho hm hd
  rw [radical hm.ne_zero he ha hb hne] at htd hj
  simp only [pair,eval_mul,eval_sub,eval_X,eval_C] at hx
  have hu : (quad (a+b) (a*b)).eval 0 = 1 := by simp [quad]
  by_cases hh : c = d
  · rw [hh] at he hx htd hj
    rw [ite_eq_left rfl,(pair_monic a b).natDegree_mul (monic_X_sub_C _),
      pair_degree,natDegree_X_sub_C] at htd
    have hg : pair d d = (X-C d)^2 := by rw [pair,sq]
    rw [he,hg,ite_eq_left rfl,reverse_mul_of_domain,reverse_pow,reverse_pow,
      reverse_mul_of_domain,reverse_pair,reverse_linear,short ht (by omega)] at hj
    have hr := double hu (by simp) hj
    rw [show 1-C d*X = quad d 0 by simp [quad]] at hr
    refine double_root (rows hr) ?_ hv
    linear_combination hx
  rw [ite_eq_right hh,(pair_monic a b).natDegree_mul (pair_monic c d),
    pair_degree,pair_degree] at htd
  rw [he,ite_eq_right hh,reverse_mul_of_domain,reverse_pow,reverse_mul_of_domain,
    reverse_pair,reverse_pair,short ht (by omega),coeff_eq_zero_of_natDegree_lt
      (by omega : T.natDegree < 2)] at hj
  have hr := separate hu (by simp [quad]) hj
  refine simple_pair (rows hr) ?_ hv
  linear_combination hx

theorem impossible (h : Data 2 3 7 3 49 11 P Q R f J) (hs : Orders f)
    (ho : Orbits f l 4 1) (ha : l.rootMultiplicity a = 5)
    (hp : Cover.Character 7 4 14 P) (hq : Cover.Character 7 4 21 Q) : False := by
  have hm : l.Monic := by
    have hh := h.monic
    rw [Monic,ho.split,leadingCoeff_mul,(monic_X_pow _).leadingCoeff,
      one_mul,leadingCoeff_expand ho.pp] at hh
    exact hh
  have hd : l.natDegree = 12 := by
    have hh := ho.total
    rw [h.degree] at hh
    omega
  obtain ⟨g,hg⟩ := balance h hs ho hp hq
  obtain ⟨b,hne,hb⟩ := hg.partner h.jn ho.ne ho.nz ha
  obtain ⟨L,hm',hd',he,ha',hb'⟩ := factor_pair hm hd ha hb hne
  have hx := hg.position h.jn ho ha hb hne hd' he
  obtain ⟨c,d,rfl⟩ := quadratic hm' hd'
  obtain ⟨W,hc⟩ := h.clock
  refine exclude ho hm hd hc he ha' hb' hne ?_ hx
  have hn := ho.nz
  rw [he] at hn
  simp [pair] at hn
  exact mul_ne_zero hn.1.1 hn.1.2

end J2.Five399
