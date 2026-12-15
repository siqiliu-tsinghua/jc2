module

public import J2.DoubleSeven.Taylor

/-! # Scalar equations for the first two variations of the centered rows -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {z ε u w a b c d r s n p q i j k t v : K}
    {F G H L M N : K[X]}
open TwoTwentyEight
variable {l o x : K}

def f₁ (n : K) := n-3
def f₂ (r n p : K) := 2*n+p-5*r
def f₃ (r s n p q : K) := 3*r*n+3*p+q-7*s
def j₁ (n a : K) := a-3*n+6
def j₂ (r n p a b : K) := 2*a+n^2+b-5*(2*n+p)+15*r
def j₃ (r s n p q a b c : K) := 3*r*a+3*n^2+3*n*p+3*b+c-7*(3*r*n+3*p+q)+28*s

structure Scalar (r s n p q a b c u w l o : K) : Prop where
  a₁ : f₁ n+u+7*w = 0
  a₂ : f₂ r n p+3*u+11*w*r = 0
  a₃ : f₃ r s n p q+5*u*r+15*w*s = 0
  b₁ : j₁ n a+2*w*f₁ n+2*l+6*o = 0
  b₂ : j₂ r n p a b+u*f₁ n+4*w*f₂ r n p+5*l+9*o*r = 0
  b₃ : j₃ r s n p q a b c+2*u*f₂ r n p+6*w*f₃ r s n p q+8*l*r+12*o*s = 0

namespace Shape

theorem coefficients (v : Shape F G H ε z d r s n p q a b c) (e : EndPoint z ε) :
    diff₁ 4 ε z F = d*(2*f₁ n) ∧
    diff₁ 2 ε z G = d^2*(2*f₂ r n p) ∧
    diff₁ 0 ε z H = d^3*(2*f₃ r s n p q) ∧
    diff₂ 4 ε z F = d*(4*j₁ n a) ∧
    diff₂ 2 ε z G = d^2*(4*j₂ r n p a b) ∧
    diff₂ 0 ε z H = d^3*(4*j₃ r s n p q a b c) := by
  have t : Taylor ε z F (d*1) (d*n) (d*a) := by rw [mul_one]; exact v.first
  rw [t.eval₁,(v.mid e).eval₁,(v.last e).eval₁,t.eval₂,(v.mid e).eval₂,(v.last e).eval₂]
  norm_num [f₁,f₂,f₃,j₁,j₂,j₃]
  all_goals repeat' apply And.intro
  all_goals ring_nf; simp

set_option maxHeartbeats 450000 in
theorem scalar [CharZero K] (v : Shape F G H ε z d r s n p q a b c) (e : EndPoint z ε)
    (hd : d ≠ 0) (g : Flow F G H ε z u w l o) :
    Scalar r s n p q a b c (u/d) (w/2) (l/(12*d)) (o/12) := by
  obtain ⟨a₁,a₂,a₃,b₁,b₂,b₃⟩ := g
  obtain ⟨h₁,h₂,h₃,k₁,k₂,k₃⟩ := v.coefficients e
  rw [h₁,v.first.value] at a₁
  rw [h₂,v.first.value,(v.mid e).value] at a₂
  rw [h₃,(v.mid e).value,(v.last e).value] at a₃
  rw [k₁,h₁,v.first.value] at b₁
  rw [k₂,h₁,h₂,v.first.value,(v.mid e).value] at b₂
  rw [k₃,h₂,h₃,(v.mid e).value,(v.last e).value] at b₃
  constructor
  · field_simp
    linear_combination a₁
  · field_simp
    apply mul_left_cancel₀ hd
    linear_combination a₂
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination a₃
  · field_simp
    apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
    linear_combination b₁
  · field_simp
    apply mul_left_cancel₀ hd
    linear_combination b₂
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination b₃

end Shape

end J2.DoubleSeven
