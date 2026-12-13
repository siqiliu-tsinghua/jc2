module

public import J2.Double.Quadratic
public import J2.Univariate.Valuation

/-! # The threefold root at (50,75) -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Quadratic

variable {K : Type*} [Field K] [CharZero K] {S T L : Plane K}
  {G : Polynomial K} {J : K}

local notation "B" => slice S 0
local notation "U" => slice T 1
local notation "V" => slice T 0

theorem no75 (h : Small 5 2 3 21 2 1 S T L G J) : False := by
  have e := top_row h
  rw [slice_moveY_pow,mul_one] at e
  have he : eulerOp 35 2 (2*U*V) = C (3:K)⁻¹*(C J*X^21) :=
    euler_scaled (by norm_num) (by rw [map_ofNat]; exact e.symm)
  have hn := nz_of_euler_ne he (mul_ne_zero (C_ne_zero.mpr (by norm_num))
    (mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero _ X_ne_zero)))
  have hu := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hv := right_ne_zero_of_mul hn
  have hd : X^21 ∣ 2*U*V :=
    euler_dvd he (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (by intro i hi; omega)
  have hd' := xt_mul (left_ne_zero_of_mul hn) hv hd
  rw [natTrailingDegree_mul (by norm_num) hu,xt_zero (by norm_num : (2:Polynomial K).eval 0 ≠ 0),
    zero_add] at hd'
  have hu' : (U).natDegree ≤ 9 := h.tw.slice_degree (by decide)
  have hv' : (V).natDegree ≤ 12 := h.tw.slice_degree (by decide)
  have hu₁ := natTrailingDegree_le_natDegree U
  have hv₁ := natTrailingDegree_le_natDegree V
  have h₁ := second_row h
  have h₂ : eulerOp 20 1 (V^2-B*U^2) = C (6:K)⁻¹*(C J*(X^21*slice (moveY G^2) 1)) :=
    euler_scaled (by norm_num) (by rw [map_ofNat]; exact h₁.symm)
  have hr : X^20 ∣ V^2-B*U^2 := euler_dvd h₂
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _) _) (by intro i hi; omega)
  have hdv : X^20 ∣ V^2 := xpow_pow (dvd_of_xt (by omega : 12 ≤ (V).natTrailingDegree)) (by decide)
  have hb : X^20 ∣ U^2*B := by rw [mul_comm]; exact (dvd_sub_right hdv).mp hr
  have hz := xt_cancel (pow_ne_zero _ hu) hb (by rw [natDegree_pow]; omega)
  apply h.split (by decide) (by decide)
  apply h.s_border
  intro n hn
  interval_cases n
  · exact hz
  · rw [s1 h,eval_zero]

end J2.Double.Quadratic
