module

public import J2.ThreeNinetyOne.Eleven.Shapes
public import J2.GD.Jet.Agree

/-! # Two coefficients of the fourth root in characteristic seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

open GD

def Missing (f : K[X]) : Prop := f.coeff 6 = 0 ∧ f.coeff 7 = 0

omit [CharP K 7] in
theorem Missing.replace (h : Missing f) (he : Agree 8 f g) : Missing g :=
  ⟨(he.coeff (by decide : 6 < 8)).symm.trans h.1,(he.coeff (by decide : 7 < 8)).symm.trans h.2⟩

omit [CharP K 7] in
theorem Missing.mul (h : Missing f) (a : K) : (f*linear a).coeff 7 = 0 := by
  rw [linear,mul_add,mul_one,coeff_add,← mul_assoc,show 7 = 6+1 from rfl,
    coeff_mul_X,coeff_mul_C,h.2,h.1,zero_mul,add_zero]

theorem high (ht : t.coeff 0 = 1) : Agree 8 (t^49) 1 := by
  have hv := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show (t-1).coeff 0 = 0 by
    rw [coeff_sub,ht,coeff_one_zero,sub_self])) (7^2)
  rw [sub_pow_char_pow _ _ 2 (p := 7),one_pow] at hv
  exact (pow_dvd_pow X (by decide : 8 ≤ 7^2)).trans hv

theorem Missing.low (h : Missing f) (ht : t.coeff 0 = 1) (he : f = g*t^49) : Missing g :=
  h.replace (by rw [he]; simpa only [mul_one] using (Agree.refl g).mul (high ht))

theorem seventh (f g : K[X]) (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) :
    (f*g^7).coeff 6 = f.coeff 6 ∧ (f*g^7).coeff 7 = f.coeff 7 + (g.coeff 1)^7 := by
  rw [← map_frobenius_expand]
  have hc (n : ℕ) :
      (f*((expand K 7) g).map (frobenius K 7)).coeff n =
        ∑ i ∈ Finset.range (n+1), f.coeff i *
          (if 7 ∣ n-i then (g.coeff ((n-i)/7))^7 else 0) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => f.coeff i*(((expand K 7) g).map (frobenius K 7)).coeff j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map,coeff_expand (by decide)]
    split
    · rfl
    rw [map_zero]
  rw [hc,hc]
  norm_num [Finset.sum_range_succ,hf,hg,add_comm]

omit [CharP K 7] in
theorem lin_coeff (a : K) (m i : ℕ) :
    (linear a^m).coeff i = (m.choose i:K)*a^i := by
  have he : linear a^m = Good.dilate a ((1+X)^m) := by simp [linear]
  rw [he,coeff_dilate,coeff_one_add_X_pow]

omit [CharP K 7] in
theorem lin_degree (a : K) (n : ℕ) : (linear a^n).natDegree ≤ n := by
  rw [natDegree_pow]
  have h : (linear a).natDegree ≤ 1 := natDegree_add_le_of_degree_le
    (by simp) (natDegree_mul_le.trans (by simp))
  simpa using Nat.mul_le_mul_left n h

theorem detect (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) (hd : f.natDegree ≤ 6)
    (hz : (f*g^7).coeff 7 = 0) : g.coeff 1 = 0 := by
  rw [(seventh _ _ hf hg).2,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 7),zero_add] at hz
  exact eq_zero_of_pow_eq_zero hz

theorem miss_power {j m n : ℕ} (ha : a ≠ 0) (hm : m ≤ 6) (hn : 0 < n) (hv : n < 7)
    (he : j = m+7*n) (h : Missing (linear a^j)) : False := by
  rw [he,pow_add,mul_comm 7, pow_mul] at h
  have hh := detect (unit_origin_pow (linear_zero a) m) (unit_origin_pow (linear_zero a) n)
    ((lin_degree _ _).trans hm) h.2
  rw [lin_coeff,Nat.choose_one_right,pow_one] at hh
  exact mul_ne_zero (Good.natCast_nonzero hn hv) ha hh

theorem mixed (ha : a ≠ b) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 1)
    (h : Missing (linear a^40*linear b^13*t)) : False := by
  have hz := h.mul b
  rw [show linear a^40*linear b^13*t*linear b =
    linear a^5*t*(linear a^5*linear b^2)^7 by ring] at hz
  have h₁ := detect (unit_origin_mul (unit_origin_pow (linear_zero a) 5) ht)
    (unit_origin_mul (unit_origin_pow (linear_zero a) 5) (unit_origin_pow (linear_zero b) 2))
    (natDegree_mul_le.trans (by have := lin_degree a 5; omega)) hz
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (linear a^5).coeff i*(linear b^2).coeff j)] at h₁
  norm_num [Finset.sum_range_succ,lin_coeff,Nat.choose] at h₁
  have he : (7:K) = 0 := CharP.cast_eq_zero K 7
  apply mul_ne_zero (show (2:K) ≠ 0 from natCast_nonzero
    (by decide : 0 < 2) (by decide : 2 < 7)) (sub_ne_zero.mpr ha)
  linear_combination a*he - h₁

theorem minus (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (h : Missing (linear a^13*t)) : False := by
  have hz := h.mul a
  rw [show linear a^13*t*linear a = t*(linear a^2)^7 by ring] at hz
  have hs := detect ht (unit_origin_pow (linear_zero a) 2) (by omega) hz
  rw [lin_coeff,Nat.choose_one_right,pow_one] at hs
  exact mul_ne_zero (Good.natCast_nonzero (by decide) (by decide : 2 < 7)) ha hs

end J2.ThreeNinetyOne.Eleven
