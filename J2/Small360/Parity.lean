module

public import J2.Poles.IntegerDouble
public import J2.Twin.Quadratic

/-! # Parity of a depressed terminal sextic with unrestricted support -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {L : K}

set_option maxHeartbeats 1800000 in
theorem parity_scalar {a b c d e f0 f1 f2 f3 f4 f5 f6 f7 f8 : K} (hn : L ≠ 0)
    (w13 : -2*f8 = 0)
    (w12 : 6*a - 4*f7 = 0)
    (w11 : 4*a*f8 + 9*b - 6*f6 = 0)
    (w10 : 2*a*f7 + 7*b*f8 + 12*c - 8*f5 = 0)
    (w9 : 5*b*f7 + 10*c*f8 + 15*d - 10*f4 = 0)
    (w8 : -2*a*f5 + 3*b*f6 + 8*c*f7 + 13*d*f8 + 18*e - 12*f3 = 0)
    (w7 : -4*a*f4 + b*f5 + 6*c*f6 + 11*d*f7 + 16*e*f8 - 14*f2 = 0)
    (w6 : -6*a*f3 - b*f4 + 4*c*f5 + 9*d*f6 + 14*e*f7 - 16*f1 = 0)
    (w5 : -8*a*f2 - 3*b*f3 + 2*c*f4 + 7*d*f5 + 12*e*f6 - 18*f0 = 0)
    (w4 : -10*a*f1 - 5*b*f2 + 5*d*f4 + 10*e*f5 = 0)
    (w3 : -12*a*f0 - 7*b*f1 - 2*c*f2 + 3*d*f3 + 8*e*f4 = 0)
    (w2 : -9*b*f0 - 4*c*f1 + d*f2 + 6*e*f3 = 0)
    (w1 : -6*c*f0 - d*f1 + 4*e*f2 = 0)
    (w0 : -3*d*f0 + 2*e*f1 = L) :
    b = 0 ∧ d = 0 ∧ f0 = 0 ∧ f2 = 0 ∧ f4 = 0 ∧ f6 = 0 ∧ f8 = 0 := by
  obtain ⟨p,q,r,u,t,rfl,rfl,rfl,rfl,rfl⟩ :
      ∃ p q r u t, a = 2*p ∧ b = 2*q ∧ c = p^2+r ∧ d = 2*p*q+u ∧ e = q^2+t :=
    ⟨a/2,b/2,c-(a/2)^2,d-2*(a/2)*(b/2),e-(b/2)^2,by ring,by ring,by ring,by ring,by ring⟩
  have hf8 : f8 = 0 := by linear_combination -w13/2
  subst f8
  have hf7 : f7 = 3*p := by linear_combination -w12/4
  subst f7
  have hf6 : f6 = 3*q := by linear_combination -w11/6
  subst f6
  have hf5 : f5 = 3*p^2 + 3*r/2 := by linear_combination -w10/8
  subst f5
  have hf4 : f4 = 6*p*q + 3*u/2 := by linear_combination -w9/10
  subst f4
  have hf3 : f3 = p^3 + 3*p*r/2 + 3*q^2 + 3*t/2 := by linear_combination -w8/12
  subst f3
  have hf2 : f2 = 3*p^2*q + 3*p*u/2 + 3*q*r/2 := by linear_combination -w7/14
  subst f2
  have hf1 : f1 = 3*p*q^2 + 3*p*t/2 + 3*q*u/2 + 3*r^2/8 := by linear_combination -w6/16
  subst f1
  have hf0 : f0 = q^3 + 3*q*t/2 + 3*r*u/4 := by linear_combination -w5/18
  subst f0
  have x₄ : p*r^2-2*r*t-u^2 = 0 := by linear_combination -2*w4/15
  have x₃ : 2*p*r*u+q*r^2-2*t*u = 0 := by linear_combination -4*w3/33
  have x₂ : r^3+12*q*r*u-6*t^2 = 0 := by linear_combination -2*w2/3 - p*x₄
  have x₁ : r^2*u = 0 := by
    linear_combination -8*w1/39 - 6*p*x₃/13 + 4*q*x₄/13
  have hr : r ≠ 0 := by
    intro hz
    subst r
    have hu : u^2 = 0 := by linear_combination -x₄
    have ht : t^2 = 0 := by linear_combination -x₂/6
    rw [eq_zero_of_pow_eq_zero hu,eq_zero_of_pow_eq_zero ht] at w0
    exact hn (by linear_combination -w0)
  have hu := (mul_eq_zero.mp x₁).resolve_left (pow_ne_zero _ hr)
  rw [hu] at x₃
  have hq : q*r^2 = 0 := by linear_combination x₃
  rw [hu,(mul_eq_zero.mp hq).resolve_right (pow_ne_zero _ hr)]
  simp

end J2.Small360
