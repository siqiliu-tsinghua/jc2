module

public import J2.GD.Positive.Theta

/-! # The polynomial identity left after completing the square on a 2:5 pair -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Quintic

variable {K : Type*} [Field K] {A H L q h : Polynomial K} {J b t : K} {n : ℕ}

def flow (n : ℕ) (H : Polynomial K) : Polynomial K :=
  (n:Polynomial K)*H-GD.radial H

theorem flow_coeff (n : ℕ) (H : Polynomial K) (i : ℕ) :
    (flow n H).coeff i = ((n:K)-i)*H.coeff i := by
  rw [flow,coeff_sub,coeff_natCast_mul,GD.radial_coeff,sub_mul]

theorem flow_le (n : ℕ) (H : Polynomial K) : (flow n H).natDegree ≤ H.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [flow_coeff,coeff_eq_zero_of_natDegree_lt hi,mul_zero]

theorem flow_origin (n : ℕ) (H : Polynomial K) : (flow n H).eval 0 = n*H.eval 0 := by
  rw [← coeff_zero_eq_eval_zero,flow_coeff,Nat.cast_zero,sub_zero,coeff_zero_eq_eval_zero]

theorem flow_square (h : Polynomial K) : flow 6 (X^2*h) = X^2 * flow 4 h := by
  simp only [flow,GD.radial,derivative_mul,derivative_X_pow]
  norm_num [map_ofNat]
  ring

def factor (H : Polynomial K) (J b t : K) :=
  30*H^2 + 24*C b*X^6*H + 16*C t*X^12 - C J*X^4

/-- H is the critical value of the quadratic in the first variable
multiplied by the sixth power of the second variable. -/
structure Balance (H A L q : Polynomial K) (J b t : K) : Prop where
  jn : J ≠ 0
  small : A.natDegree ≤ 6
  linear : L.natDegree = 1
  value : H = X^6*q-A^2
  equation : flow 6 H * factor H J b t = 16*C J*X^4*(A^2-X^12*L)

namespace Balance

theorem split [CharZero K] (h : Balance H A L q J b t) : ∃ Y, H = X^2*Y := by
  have hh := congrArg (eval 0) h.equation
  simp only [factor,eval_mul,eval_pow,eval_sub,eval_add,eval_C,eval_X,flow_origin] at hh
  norm_num at hh
  have hz : H.eval 0 = 0 := hh
  rw [h.value] at hz
  simp only [eval_sub,eval_mul,eval_pow,eval_X,zero_pow (by decide : 6 ≠ 0),zero_mul,
    zero_sub,neg_eq_zero] at hz
  have h₀ : A.eval 0 = 0 := by by_contra hn; exact pow_ne_zero 2 hn hz
  obtain ⟨W,hw⟩ := show X ∣ A from X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,h₀])
  exact ⟨X^4*q-W^2,by rw [h.value,hw]; ring⟩

/-- The unknown constants and the lower polynomial q make no contribution
before degree four in the reduced identity. -/
theorem low (s : Balance H A L q J b t) (he : H = X^2*h) :
    X^4 ∣ flow 4 h*(30*h^2-C J)+16*C J*h := by
  refine ⟨16*C J*(q-X^6*L)-flow 4 h*(24*C b*h+16*C t*X^4),?_⟩
  have hh := s.equation
  rw [he,flow_square,factor] at hh
  apply mul_left_cancel₀ (pow_ne_zero 6 (X_ne_zero : (X:Polynomial K) ≠ 0))
  have ht := he.symm.trans s.value
  linear_combination hh + 16*C J*X^4*ht

end Balance
end J2.Quintic
