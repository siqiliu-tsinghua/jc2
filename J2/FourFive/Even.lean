module

public import J2.FourFive.Leading

/-! # The odd remainders and the centering translation vanish -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F : Form K} {G : Polynomial K} {j : K}

namespace Rows

variable (w : Rows F G j)
include w

theorem leading : 4*C F.l-5*C F.s = 0 := by
  apply mul_right_cancel₀ (pow_ne_zero 5 (X_ne_zero (R := K)))
  apply mul_left_cancel₀ (by norm_num : (6:Polynomial K) ≠ 0)
  linear_combination w.e5

theorem linear : F.m = F.a*C F.s := by
  have hu : eulerOp 3 (-1) (F.m-F.a*C F.s) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 (X_ne_zero (R := K)))
    apply mul_left_cancel₀ (by norm_num : (8:Polynomial K) ≠ 0)
    simp only [eulerOp,derivative_sub,derivative_mul,derivative_C,w.da]
    push_cast
    have he := w.e4
    rw [w.da] at he
    linear_combination he+derivative F.u*w.leading
  by_contra hn
  have := euler_kernel hu (sub_ne_zero.mpr hn)
  omega

theorem vanishing (hj : j ≠ 0) : F.s = 0 ∧ F.l = 0 ∧ F.m = 0 := by
  have hm : derivative F.m = 0 := by rw [w.linear,derivative_mul,w.da,derivative_C];ring
  have he := w.e3
  rw [hm,w.linear] at he
  have hv : derivative F.b*C F.s*X^6-3*derivative F.p*C F.l*X^6-
      18*F.b*C F.s*X^5+12*C F.l*F.p*X^5 = 0 := by
    linear_combination he
  have hl := congrArg (fun t : Polynomial K => t.coeff 0) w.leading
  have hf := congrArg (fun t : Polynomial K => t.coeff 1) w.o6
  rw [mul_assoc 12] at hv
  have hh := congrArg (fun t : Polynomial K => t.coeff 7) hv
  norm_num [coeff_mul_X_pow',coeff_mul_C,coeff_C_mul,coeff_derivative,coeff_ofNat_mul] at hh hl hf
  have hs : F.s = 0 := by
    apply (mul_eq_zero.mp (show F.s*F.p.coeff 2 = 0 by
      linear_combination -2*hh/25 - 2*F.s*hf/25 + 3*F.p.coeff 2*hl/25)).resolve_right (w.p_nonzero hj)
  have hll : F.l = 0 := by rw [hs] at hl; linear_combination hl/4
  exact ⟨hs,hll,by rw [w.linear,hs,map_zero,mul_zero]⟩

theorem translate (hj : j ≠ 0) : G = 0 := by
  obtain ⟨hs,hl,hm⟩ := w.vanishing hj
  have h := w.e1
  simp only [hs,hl,hm,map_zero,mul_zero,zero_mul,sub_zero,add_zero,zero_add] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (pow_ne_zero _ X_ne_zero))).resolve_right (C_ne_zero.mpr hj))).resolve_left (by norm_num)

end Rows
end J2.FourFive
