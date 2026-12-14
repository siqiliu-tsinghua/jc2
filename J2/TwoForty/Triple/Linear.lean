module

public import J2.TwoForty.Triple.Rows

/-! # Elimination in the first, third and fifth linearized equations -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {a b a0 a2 a4 a6 a8 a10 b1 b3 b5 b7 b9 b11 b13 : K}

set_option maxHeartbeats 1400000 in
theorem linear_one (h : Laws a b)
    (hj : variation 1 (leadE a b) (leadF a b) (e1 a2 a6) (f1 b1 b5 b9) = 0)
    (hc : b9-a6 = 0) : e1 a2 a6 = 0 ∧ f1 b1 b5 b9 = 0 := by
  have h1 := congrArg (fun f : Polynomial K => f.coeff 1) hj
  have h5 := congrArg (fun f : Polynomial K => f.coeff 5) hj
  have h9 := congrArg (fun f : Polynomial K => f.coeff 9) hj
  have h13 := congrArg (fun f : Polynomial K => f.coeff 13) hj
  simp only [variation,leadE,leadF,preF,e1,f1,derivative_add,term_deriv,mul_add,add_mul,
    term_mul,term_scale,coeff_sub,coeff_add,term_coeff,coeff_zero] at h1 h5 h9 h13
  norm_num at h1 h5 h9 h13
  have ha : a2 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero h.nz h.l)
    linear_combination -3*h1/32
  subst a2
  have he : b9 = a6 := sub_eq_zero.mp hc
  subst b9
  have hb : b5 = a6*a/3 := by linear_combination -h13/12
  have hn : b1 = -a6*(3*a^2-b)/3 := by linear_combination -h9/24
  subst b5 b1
  have ht : a6 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero h.nz (h.shift (v := 6) (by norm_num)))
    linear_combination -h5/16
  simp [e1,f1,term,ht]

set_option maxHeartbeats 1800000 in
theorem linear_three (h : Laws a b)
    (hj : variation 3 (leadE a b) (leadF a b) (e3 a0 a4 a8) (f3 b3 b7 b11) = 0)
    (hc : -a4+2*a8*a-3*b11*a+b7 = 0) : e3 a0 a4 a8 = C a0 ∧ f3 b3 b7 b11 = 0 := by
  have h19 := congrArg (fun f : Polynomial K => f.coeff 19) hj
  have h15 := congrArg (fun f : Polynomial K => f.coeff 15) hj
  have h7 := congrArg (fun f : Polynomial K => f.coeff 7) hj
  have h3 := congrArg (fun f : Polynomial K => f.coeff 3) hj
  simp only [variation,leadE,leadF,preF,e3,f3,derivative_add,term_deriv,mul_add,add_mul,
    term_mul,term_scale,coeff_sub,coeff_add,term_coeff,coeff_zero] at h19 h15 h7 h3
  norm_num at h19 h15 h7 h3
  have hu : b11 = 4*a8/3 := by linear_combination h19/24
  subst b11
  have hv : b7 = a4+2*a8*a := by linear_combination hc
  subst b7
  have he : a4 = 2*a8*a := by linear_combination -h15/4
  subst a4
  have hf : b3 = 4*a8*(7*a^2+3*b)/9 := by
    apply mul_right_cancel₀ h.nz
    linear_combination h7/12
  subst b3
  have ht : a8 = 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (h.shift (v := -1) (by norm_num))
      (h.shift (v := 3) (by norm_num)))
    linear_combination -3*h3/32
  simp [e3,f3,term,ht]

set_option maxHeartbeats 2400000 in
theorem linear_five (h : Laws a b)
    (hj : variation 5 (leadE a b) (leadF a b) (e5 a2 a6 a10) (f5 b1 b5 b9 b13) = 0)
    (hc : 2*a10*a-a6-3*b13*a+b9 = 0)
    (hd : -2*(a10*a^2-a10*b+a2-a6*a-3*b13*a^2+2*b13*b-b5+2*b9*a) = 0) :
    a10 = 0 := by
  have h21 := congrArg (fun f : Polynomial K => f.coeff 21) hj
  have h17 := congrArg (fun f : Polynomial K => f.coeff 17) hj
  have h13 := congrArg (fun f : Polynomial K => f.coeff 13) hj
  have h9 := congrArg (fun f : Polynomial K => f.coeff 9) hj
  have h1 := congrArg (fun f : Polynomial K => f.coeff 1) hj
  simp only [variation,leadE,leadF,preF,e5,f5,derivative_add,term_deriv,mul_add,add_mul,
    term_mul,term_scale,coeff_sub,coeff_add,term_coeff,coeff_zero] at h21 h17 h13 h9 h1
  norm_num at h21 h17 h13 h9 h1
  have hu : b13 = 4*a10/3 := by linear_combination h21/48
  subst b13
  have hv : b9 = 2*a10*a+a6 := by linear_combination hc
  subst b9
  have he : a6 = 2*a10*a := by linear_combination -h17/12
  subst a6
  have hf : b5 = (9*a10*a^2+5*a10*b+3*a2)/3 := by linear_combination hd/2
  subst b5
  have hp : a2 = a10*(a^2+b) := by linear_combination -h13/8
  subst a2
  have hq : b1 = 4*a10*a*(2*a^2+3*b)/9 := by linear_combination h9/12
  subst b1
  apply mul_right_cancel₀ (mul_ne_zero h.nz (mul_ne_zero h.k h.l))
  linear_combination -3*h1/16

end J2.TwoForty.First
