module

public import J2.SevenNine.Highest

/-! # Ten scalar equations for the highest bracket and its odd correction -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {a b c d e h k j s v l m r : K} {f g w : K[X]}

structure Crown (a b c d e h k j : K) : Prop where
  h0 : 9*a-7*d = 0
  h1 : 18*b+2*a*d-14*e = 0
  h2 : 27*c+11*b*d-5*a*e-21*h = 0
  h3 : 20*c*d+4*b*e-12*a*h-28*k = 0
  h4 : 13*c*e-3*b*h-19*a*k = 0
  h5 : 6*c*h-10*b*k = 0
  h6 : -2*c*k = j
  jn : j ≠ 0

structure First (a b d e s l m : K) : Prop where
  e0 : -42*l+54*s = 0
  e1 : -25*a*l-56*m+41*s*d = 0
  e2 : -8*b*l-39*a*m+28*s*e = 0

private theorem convolution (f g : Polynomial K) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j*g.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k)]

namespace Crest
variable (p : Crest f g w s j v)
include p

set_option maxHeartbeats 700000 in
theorem crown [CharZero K] :
    Crown (f.coeff 1) (f.coeff 2) (f.coeff 3) (g.coeff 1) (g.coeff 2)
      (g.coeff 3) (g.coeff 4) j := by
  have he := p.tilt
  rw [Tilt,mul_assoc,mul_assoc] at he
  have hf := natDegree_le_iff_coeff_eq_zero.mp p.fp
  have hg := natDegree_le_iff_coeff_eq_zero.mp p.gp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,p.jn⟩
  · have ht := congrArg (fun r : K[X] => r.coeff 0) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 1) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 2) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 3) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 4) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 5) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    first | linear_combination ht/2 | linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 6) he
    norm_num [coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,
      coeff_derivative,p.f0,p.g0,hf,hg] at ht
    linear_combination ht

set_option maxHeartbeats 500000 in
theorem first : First (f.coeff 1) (f.coeff 2) (g.coeff 1) (g.coeff 2) s
    (w.coeff 0) (w.coeff 1) := by
  have he := p.extra
  have hw := natDegree_le_iff_coeff_eq_zero.mp p.rp
  constructor
  · have ht := congrArg (fun r : K[X] => r.coeff 0) he
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,coeff_X,
      coeff_derivative,coeff_C,p.f0,p.g0,hw] at ht
    linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 1) he
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,coeff_X,
      coeff_derivative,coeff_C,p.f0,p.g0,hw] at ht
    linear_combination ht
  · have ht := congrArg (fun r : K[X] => r.coeff 2) he
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul_X_pow,convolution,
      Finset.sum_range_succ,coeff_X,
      coeff_derivative,coeff_C,p.f0,p.g0,hw] at ht
    linear_combination ht
end Crest

end J2.SevenNine
