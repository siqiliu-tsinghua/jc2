module

public import J2.TwoTwenty.Prefix

/-! # The physical fourth coefficient in the centered coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {p b : Polynomial K} {d : K}

def quartic {R : Type*} [CommRing R] (s a b c e : R) :=
  s^2+(3*b-6*a^2)*s-e+6*a*c+3*b^2-15*a^2*b+5*a^4

theorem prefix_shift {R : Type*} [CommRing R] (u v : R) :
    prefixPoly (2*u) (v-u) =
      60*v^7-252*u^2*v^5+420*u^4*v^3-420*u^6*v+192*u^7 := by
  unfold prefixPoly
  ring

theorem mul_row (u v : Polynomial K) (i : ℕ) :
    (u*v).coeff i = ∑ j ∈ Finset.range (i+1), u.coeff j*v.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => u.coeff a*v.coeff b)]

theorem seventh (hb : b.coeff 0 = -1) :
    (b^7).coeff 4 = 7*b.coeff 4-42*b.coeff 1*b.coeff 3-21*(b.coeff 2)^2+
      105*(b.coeff 1)^2*b.coeff 2-35*(b.coeff 1)^4 := by
  rw [show b^7 = (b*b*b)*(b*b*(b*b)) by ring]
  norm_num [mul_row,Finset.sum_range_succ,hb]
  ring

theorem fifth (hb : b.coeff 0 = -1) :
    (b^5).coeff 2 = 5*b.coeff 2-10*(b.coeff 1)^2 := by
  rw [show b^5 = b*b*(b*b*b) by ring]
  norm_num [mul_row,Finset.sum_range_succ,hb]
  ring

theorem centered_fourth [CharZero K] (hb : b.coeff 0 = -1)
    (hf : (prefixPoly (C (2*d)*X) (b-C d*X)).coeff 4 = 0) :
    quartic (d^2) (b.coeff 1) (b.coeff 2) (b.coeff 3) (b.coeff 4) = 0 := by
  rw [map_mul,map_ofNat C,mul_assoc,prefix_shift] at hf
  have term (m n i : ℕ) : ((i:Polynomial K)*(C d*X)^m*b^n).coeff 4 =
      i*d^m*((X^m*b^n).coeff 4) := by
    rw [mul_pow,← map_pow,mul_assoc (i:Polynomial K),mul_assoc,coeff_natCast_mul,coeff_C_mul]
    ring
  have h₀ : (X^4*b^3).coeff 4 = -1 := by
    have hx := coeff_X_pow_mul (b^3) 4 0
    rw [zero_add,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hb] at hx
    norm_num at hx
    exact hx
  have h₁ : (X^2*b^5).coeff 4 = (b^5).coeff 2 := coeff_X_pow_mul (b^5) 2 2
  have h₂ : (X^6*b).coeff 4 = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) 4 (by decide : 4 < 6)
  have h₃ : (192*(C d*X)^7).coeff 4 = 0 := by
    rw [mul_pow]
    exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) 4 (by decide : 4 < 7)
  have h₄ := term 2 5 252
  have h₅ := term 4 3 420
  have h₆ := term 6 1 420
  norm_num only [Nat.cast_ofNat,pow_one] at h₄ h₅ h₆
  rw [coeff_add,coeff_sub,coeff_add,coeff_sub,h₄,h₅,h₆,h₁,h₀,h₂,h₃,fifth hb] at hf
  have h₇ : (60*b^7).coeff 4 = 60*(b^7).coeff 4 := by
    norm_num
  rw [h₇,seventh hb] at hf
  unfold quartic
  apply mul_left_cancel₀ (by norm_num : (420:K) ≠ 0)
  linear_combination -hf

end J2.TwoTwenty
