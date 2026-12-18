module

public import J2.Small360.Common

/-! # Two scalar possibilities for the normalized quartic clock -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f g S : K[X]} {b c z t : K}

theorem clock_scalar {u v w t L : K} (hc : c ≠ 0)
    (h₂ : 12*u*c = 0) (h₃ : 16*u*b+7*v*c = c)
    (h₄ : 20*u+11*v*b+2*w*c = b) (h₅ : 15*v+6*w*b-3*t*c = 1)
    (h₆ : 10*w+t*b-8*L*c = 0) (h₇ : 5*t-4*L*b = 0) :
    (3*b^2 = 5*c ∧ 1764*c^3*L^2 = 540) ∨
    (b^2 = 4*c ∧ 1764*c^3*L^2 = 2500) := by
  have h₀ : u = 0 := by
    apply mul_right_cancel₀ hc
    linear_combination h₂/12
  subst u
  have a₁ : 7*v = 1 := by
    apply mul_right_cancel₀ hc
    linear_combination h₃
  have a₂ : 7*c*w = -2*b := by linear_combination 7*h₄/2 - 11*b*a₁/2
  have a₃ : 21*c^2*t = 8*c-12*b^2 := by linear_combination -7*c*h₅ + 15*c*a₁ + 6*b*a₂
  have a₄ : 42*c^3*L = -b*(3*b^2+13*c) := by
    linear_combination -21*c^2*h₆/4 + 15*c*a₂/2 + b*a₃/4
  have he : (3*b^2-5*c)*(b^2-4*c) = 0 := by
    linear_combination 21*c^3*h₇/2 - 5*c*a₃/2 + b*a₄
  have hd : c^3*(1764*c^3*L^2) = b^2*(3*b^2+13*c)^2 := by
    linear_combination (42*c^3*L-b*(3*b^2+13*c))*a₄
  rcases mul_eq_zero.mp he with h|h
  · left
    refine ⟨sub_eq_zero.mp h,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 hc)
    rw [hd,sub_eq_zero.mp h]
    linear_combination 108*c^2*h
  right
  refine ⟨sub_eq_zero.mp h,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 hc)
  rw [hd,sub_eq_zero.mp h]
  ring

set_option maxHeartbeats 1100000 in
theorem clock_rows (hc : c ≠ 0) (hs : S.natDegree = 4)
    (h : Clock 4 5 (X^3*(X^2+C b*X+C c)) S 1) :
    (3*b^2 = 5*c ∧ 1764*c^3*S.leadingCoeff^2 = 540) ∨
    (b^2 = 4*c ∧ 1764*c^3*S.leadingCoeff^2 = 2500) := by
  have ht (i : ℕ) (hi : 4 < i) : S.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← coeff_natDegree,hs]
  have he := h.eqn
  rw [show X^3*(X^2+C b*X+C c) = X^5+C b*X^4+C c*X^3 by ring] at he
  have h' (i : ℕ) := congrArg (fun p : K[X] => p.coeff i) he
  have e2 := h' 2
  have e3 := h' 3
  have e4 := h' 4
  have e5 := h' 5
  have e6 := h' 6
  have e7 := h' 7
  norm_num only [Nat.cast_ofNat,map_one,one_mul,coeff_sub,coeff_ofNat_mul,coeff_product,
    coeff_derivative,Finset.sum_range_succ,coeff_add,coeff_C_mul,coeff_X_pow]
    at e2 e3 e4 e5 e6 e7
  norm_num at e2 e3 e4 e5 e6 e7
  simp (disch := decide) only [ht,mul_zero,zero_mul,add_zero,zero_add] at e7
  apply clock_scalar (u := S.coeff 0) (v := S.coeff 1) (w := S.coeff 2)
    (t := S.coeff 3) hc
  · rw [e2.resolve_right hc]; ring
  · linear_combination e3
  · linear_combination e4
  · linear_combination e5
  · linear_combination e6
  · linear_combination e7

end J2.Small360
