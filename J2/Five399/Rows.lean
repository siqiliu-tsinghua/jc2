module

public import J2.Five399.Log

/-! # The first four coefficients of the logarithmic derivative -/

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

structure Rows (u v w z t e s : K) : Prop where
  row0 : s*w-7*t-8*u = 0
  row1 : -14*e+s*t*w-s*u*w-2*s*z-t*u+7*t*w+8*u*w+16*v = 0
  row2 : e*s*w+6*e*u+14*e*w-s*t*u*w-2*s*t*z+2*s*u*z+s*v*w+t*u*w+9*t*v-7*t*z-8*u*z-16*v*w = 0
  row3 : -e*s*u*w-2*e*s*z-6*e*u*w+2*e*v-14*e*z+2*s*t*u*z+s*t*v*w-2*s*v*z-t*u*z-9*t*v*w+16*v*z = 0

set_option maxHeartbeats 800000 in
theorem rows (h : X^4 ∣ logRow (quad u v) (quad w z) (1+C t*X+C e*X^2) s) :
    Rows u v w z t e s := by
  have h₀ : logRow (quad u v) (quad w z) (1+C t*X+C e*X^2) s =
      C (s*w-7*t-8*u)*X^0+
      C (-14*e+s*t*w-s*u*w-2*s*z-t*u+7*t*w+8*u*w+16*v)*X^1+
      C (e*s*w+6*e*u+14*e*w-s*t*u*w-2*s*t*z+2*s*u*z+s*v*w+t*u*w+9*t*v-7*t*z-8*u*z-16*v*w)*X^2+
      C (-e*s*u*w-2*e*s*z-6*e*u*w+2*e*v-14*e*z+2*s*t*u*z+s*t*v*w-2*s*v*z-t*u*z-9*t*v*w+16*v*z)*X^3+
      C (2*e*s*u*z+e*s*v*w+6*e*u*z-2*e*v*w-2*s*t*v*z+9*t*v*z)*X^4+
      C (-2*e*s*v*z+2*e*v*z)*X^5 := by
    simp only [logRow,quad,derivative_mul,derivative_pow,
      derivative_C,derivative_one,derivative_X,map_add,map_sub,map_neg,map_mul,
      map_natCast,map_ofNat]
    ring
  rw [h₀] at h
  constructor
  · have hh := X_pow_dvd_iff.mp h 0 (by decide)
    simp only [coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := X_pow_dvd_iff.mp h 1 (by decide)
    simp only [coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := X_pow_dvd_iff.mp h 2 (by decide)
    simp only [coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := X_pow_dvd_iff.mp h 3 (by decide)
    simp only [coeff_add,coeff_C_mul_X_pow] at hh
    norm_num at hh ⊢
    exact hh

end J2.Five399
