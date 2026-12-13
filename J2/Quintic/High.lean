module

public import J2.Quintic.Low

/-! # The opposite end forces the missing fifth coefficient -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Quintic

variable {K : Type*} [Field K] [CharZero K]
  {A H L q : Polynomial K} {J b t : K}

omit [CharZero K] in
theorem factor_tail (H : Polynomial K) (J b t : K) :
    (24*C b*X^6*H + 16*C t*X^12 - C J*X^4).natDegree ≤
      max (6+H.natDegree) 12 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le_max
    · apply natDegree_mul_le_of_le _ le_rfl
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have hh := natDegree_mul_le (p := (24:Polynomial K)) (q := C b)
      rw [natDegree_ofNat,natDegree_C] at hh
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have hh := natDegree_mul_le (p := (16:Polynomial K)) (q := C t)
      rw [natDegree_ofNat,natDegree_C] at hh
      omega
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem first_degree (H : Polynomial K) : (30*H^2).natDegree = 2*H.natDegree := by
  rw [show (30:Polynomial K) = C 30 by norm_num [map_ofNat],
    natDegree_C_mul (by norm_num : (30:K) ≠ 0),natDegree_pow]

omit [CharZero K] in
theorem factor_eq (H : Polynomial K) (J b t : K) :
    factor H J b t = 30*H^2+(24*C b*X^6*H+16*C t*X^12-C J*X^4) := by
  rw [factor]; ring

namespace Balance

theorem rhs (h : Balance H A L q J b t) :
    (flow 6 H * factor H J b t).natDegree = 17 := by
  have hl : L ≠ 0 := fun hz => by have := h.linear; rw [hz,natDegree_zero] at this; omega
  have hp : (A^2-X^12*L).natDegree = 13 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt,natDegree_X_pow_mul _ hl,h.linear]
    · rw [natDegree_X_pow_mul _ hl,h.linear,natDegree_pow]
      have := h.small; omega
  have hz : A^2-X^12*L ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hp; omega
  have hn : 16*J ≠ 0 := mul_ne_zero (by norm_num) h.jn
  rw [h.equation,show (16:Polynomial K)*C J = C (16*J) by rw [map_mul,map_ofNat],
    mul_assoc,natDegree_C_mul hn,natDegree_X_pow_mul _ hz,hp]

theorem degree (h : Balance H A L q J b t) : H.natDegree ≤ 6 := by
  by_contra! hd
  have hz : H ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  have he : (flow 6 H).coeff H.natDegree ≠ 0 := by
    rw [flow_coeff,coeff_natDegree]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hd.ne)) (leadingCoeff_ne_zero.mpr hz)
  have h₁ := le_antisymm (flow_le 6 H) (le_natDegree_of_ne_zero he)
  have h₂ : (factor H J b t).natDegree = 2*H.natDegree := by
    rw [factor_eq,natDegree_add_eq_left_of_natDegree_lt,first_degree]
    rw [first_degree]
    exact (factor_tail _ _ _ _).trans_lt (by omega)
  have h₃ : flow 6 H ≠ 0 := fun hz => he (by rw [hz,coeff_zero])
  have h₄ : factor H J b t ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h₂; omega
  have ht := h.rhs
  rw [natDegree_mul h₃ h₄,h₁,h₂] at ht
  omega

theorem impossible (h : Balance H A L q J b t) : False := by
  have hd := h.degree
  have h₁ : (factor H J b t).natDegree ≤ 12 := by
    rw [factor_eq]
    refine (natDegree_add_le _ _).trans (max_le ?_ ((factor_tail _ _ _ _).trans (by omega)))
    rw [first_degree]; omega
  have h₂ : (flow 6 H).natDegree ≤ 4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [flow_coeff]
    by_cases hv : i = 5
    · rw [hv,h.zero_five,mul_zero]
    by_cases hh : i = 6
    · rw [hh,sub_self,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]
  have ht := natDegree_mul_le_of_le h₂ h₁
  rw [h.rhs] at ht
  omega

end Balance
end J2.Quintic
