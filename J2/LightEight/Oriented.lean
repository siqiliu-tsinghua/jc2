module

public import J2.LightEight.Rates

/-! # Use the seventh moment to simplify the oriented cubic derivative -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)
variable {o l h' u' v' : K}

theorem coordinates (he : EndPoint z ε) (hd : (mid w).eval z = d) :
    gap w = 2*d-ε ∧ prod w = d*(d-ε) := by
  subst d
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [mid,gap,prod]; constructor <;> ring

private theorem slope_span (he : EndPoint z ε) (P Q : K[X]) :
    ε*(derivative (P+span K*Q)).eval z = ε*(derivative P).eval z+Q.eval z := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [span,derivative_mul]; ring

private theorem mid_slope (w : K) : derivative (mid w) = 1 := by simp [mid]

namespace Solution
variable (s : Solution w b e g x y F G H) (h : Rates F G H ε z d m p q)
    (he : EndPoint z ε) (hd : (mid w).eval z = d)
include s h he hd

theorem first_rate : d*m = ε+(e*d+gap w*g) := by
  rw [h.first,s.first,slope_span he,mid_slope,eval_one,mul_one,lineE,
    eval_add,eval_mul,eval_C,eval_C,hd]

theorem next_rate : d^2*p = 2*(x-1)*ε*d+(prod w*g+b*d^2) := by
  rw [h.second,s.second,slope_span he,tail₂]
  norm_num [derivative_mul,derivative_pow,mid_slope,hd]
  ring

theorem third_rate : d^3*q = 3*(y-3*x+2)*ε*d^2+(tail₃ w b e g x y).eval z := by
  rw [h.third,s.third,slope_span he]
  norm_num [derivative_mul,derivative_pow,mid_slope,hd]
  ring

theorem difference (hn : d ≠ 0) : d*(m-p) = d*(e+g-b)+ε*(3-2*x) := by
  obtain ⟨hm,hv⟩ := coordinates he hd
  have h₁ := s.first_rate h he hd
  have h₂ := s.next_rate h he hd
  rw [hm] at h₁
  rw [hv] at h₂
  apply mul_left_cancel₀ hn
  linear_combination d*h₁-h₂

set_option maxHeartbeats 900000 in
theorem combined (hn : d ≠ 0) :
    d*prod w*(q-(2*x-3)*p) = ε*(prod w*(-4*x^2+x+3*y)-(x^2-y)) := by
  obtain ⟨hm,hv⟩ := coordinates he hd
  have h₂ := s.next_rate h he hd
  have h₃ := s.third_rate h he hd
  have ht := s.constraint
  simp only [tail₃,inner,tail₂,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_ofNat,hd] at h₃
  simp only [defect,hm,hv] at h₂ h₃ ht ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination d*(d-ε)*h₃-d*(d-ε)*d*(2*x-3)*h₂-d*ht

end Solution

end J2.LightEight
