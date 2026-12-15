module

public import J2.OuterFour.Problem
public import J2.Good.Horner

/-! # The ninth-degree equation for the simple orbit -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour GD

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}

/-- The degree-nine factor of the missing sixteenth coefficient. -/
def ninth : List ℤ :=
  [-1048576,6488064,-18743296,32800768,-38019072,30098432,-16206848,5705472,-1188640,111435]

def binom (z : K) : ℕ → K
  | 0 => 1
  | i+1 => (2*(i:K)-3)*z*binom z i/(2*(i+1))

variable [CharZero K]

theorem binomial (hg : Jet 3 2 17 (1-C z*X) g) (i : ℕ) (hi : i < 17) :
    g.coeff i = binom z i := by
  induction i with
  | zero => rw [binom,coeff_zero_eq_eval_zero,hg.value]
  | succ i ih =>
    have hh := hg.recurrence (i+1) hi
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at hh
    · rw [binom,← ih (by omega)]
      have hn := (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero i)
      rw [Nat.cast_succ] at hn
      rw [eq_div_iff (mul_ne_zero (by norm_num) hn)]
      norm_num [coeff_sub,coeff_C_mul,coeff_X,Polynomial.coeff_one] at hh
      linear_combination hh
    intro j _ hj
    rw [coeff_sub,Polynomial.coeff_one,coeff_C_mul,coeff_X,ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

omit [CharZero K] in
theorem joint (hg : Jet 3 2 17 (1-C z*X) g) :
    Jet 3 2 17 ((1-X)^6*(1-C z*X)) (g*(1-X)^9) := by
  refine ⟨by decide,by simp,by simp [hg.value],?_⟩
  rw [show (g*(1-X)^9)^2-((1-X)^6*(1-C z*X))^3 =
      (g^2-(1-C z*X)^3)*(1-X)^18 by ring]
  exact dvd_mul_of_dvd_left hg.agree _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem last_term (hg : Jet 3 2 17 (1-C z*X) g) :
    (g*(1-X)^9).coeff 16 = 9*z^7*Check.Horner.val z ninth/2147483648 := by
  have hw (i : ℕ) : ((1-X:K[X])^9).coeff i = -((-1)^(9-i)*(Nat.choose 9 i:K)) := by
    rw [show (1-X:K[X])^9 = -(X+C (-1))^9 by rw [map_neg,map_one]; ring,
      coeff_neg,coeff_X_add_C_pow]
  rw [coeff_product]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,hw]
  repeat' rw [binomial hg _ (by decide)]
  norm_num [binom,Check.Horner.val,ninth,Nat.choose]
  ring

omit [CharZero K] in
theorem reverse_linear (z : K) : (X-C z).reverse = 1-C z*X := by
  ext i
  rw [coeff_reverse,natDegree_X_sub_C]
  by_cases hi : i ≤ 1
  · rw [revAt_le hi]
    interval_cases i <;> norm_num [coeff_sub,coeff_C_mul,coeff_C,coeff_X,Polynomial.coeff_one]
  rw [revAt_eq_self_of_lt (by omega),coeff_sub,coeff_X,coeff_C,coeff_sub,Polynomial.coeff_one,
    coeff_C_mul,coeff_X]
  split_ifs <;> first | omega | ring

theorem ninth_eq (hm : Mother (X-C z) 1) : Check.Horner.val z ninth = 0 := by
  have hz : z ≠ 0 := by simpa using hm.zero
  obtain ⟨G,hg,hd⟩ := hm.jet
  rw [reverse_linear] at hg
  obtain ⟨g,h⟩ := jet_exists 3 17 (n := 2) (f := 1-C z*X) (by decide) (by simp)
  have he := (joint h).unique hg 16 (by decide)
  rw [last_term h,coeff_eq_zero_of_natDegree_lt (by omega),div_eq_zero_iff] at he
  exact (mul_eq_zero.mp (he.resolve_right (by norm_num))).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 7 hz))

theorem position (g : Problem 4 H f u v h t J) :
    ∃ z, H = X-C z ∧ Check.Horner.val z ninth = 0 ∧ h.eval z = 0 := by
  obtain ⟨z,hz,hs⟩ := g.simple
  have hm : Mother H 1 := g.mother
  have he : H = X-C z := eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C z) hm.monic
    (dvd_iff_isRoot.mpr hz) (by rw [hm.degree,natDegree_X_sub_C])
  rw [he] at hm
  exact ⟨z,he,ninth_eq hm,hs.zero⟩

end J2.MixedOrbit
