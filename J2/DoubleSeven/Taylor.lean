module

public import J2.DoubleSeven.Endpoint
public import J2.DoubleSeven.Centered

/-! # Two Taylor coefficients of the centered rows in the oriented coordinate -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {z ε u w a b c d r s n p q i j k t v : K}
    {F G H L M N : K[X]}
open TwoTwentyEight

/-- The expansion at z, in the oriented coordinate ε(y-z). -/
structure Taylor (ε z : K) (F : K[X]) (a b c : K) : Prop where
  value : F.eval z = a
  slope : ε*(derivative F).eval z = b
  bend : (derivative (derivative F)).eval z = 2*c

namespace Taylor

theorem add (x : Taylor ε z F a b c) (y : Taylor ε z G i j k) :
    Taylor ε z (F+G) (a+i) (b+j) (c+k) := by
  constructor
  · rw [eval_add,x.value,y.value]
  · rw [derivative_add,eval_add,mul_add,x.slope,y.slope]
  · rw [derivative_add,derivative_add,eval_add,mul_add,x.bend,y.bend]

theorem mul (x : Taylor ε z F a b c) (y : Taylor ε z G i j k) (e : EndPoint z ε) :
    Taylor ε z (F*G) (a*i) (b*i+a*j) (c*i+b*j+a*k) := by
  constructor
  · rw [eval_mul,x.value,y.value]
  · rw [derivative_mul,eval_add,eval_mul,eval_mul,x.value,y.value,← x.slope,← y.slope]
    ring
  · simp only [derivative_mul,derivative_add,eval_add,eval_mul,x.value,y.value,x.bend,y.bend]
    rw [← x.slope,← y.slope]
    linear_combination -2*(derivative F).eval z*(derivative G).eval z*e.sq

theorem scale (x : Taylor ε z F a b c) (u : K) :
    Taylor ε z (C u*F) (u*a) (u*b) (u*c) := by
  constructor <;> simp only [derivative_mul,derivative_C,zero_mul,zero_add,
    eval_mul,eval_C]
  · rw [x.value]
  · rw [← x.slope]; ring
  · rw [x.bend]; ring

theorem form (x : Taylor ε z F a b c) (hp : F = G) (ha : a = i)
    (hb : b = j) (hc : c = k) : Taylor ε z G i j k := by
  subst G i j k
  exact x

theorem eval₁ (x : Taylor ε z F (d*a) (d*b) (d*c)) (l : ℕ) :
    diff₁ l ε z F = d*(2*b+(2*l-14)*a) := by
  rw [diff₁,x.value,mul_assoc 2 ε,x.slope]
  ring

theorem eval₂ (x : Taylor ε z F (d*a) (d*b) (d*c)) (l : ℕ) :
    diff₂ l ε z F = d*(4*c+(4*l-28)*b+(2*l*((l:K)-1)-28*l+112)*a) := by
  rw [diff₂,x.value,x.bend,mul_assoc _ ε,x.slope]
  ring

end Taylor

/-- Use centered numerators for the last two rows. -/
structure Shape (F G H : K[X]) (ε z d r s n p q a b c : K) : Prop where
  first : Taylor ε z F d (d*n) (d*a)
  second : Taylor ε z (var₂ F G) (d^2*(r-1)) (d^2*p) (d^2*b)
  third : Taylor ε z (var₃ F G H) (d^3*(s-3*r+2)) (d^3*q) (d^3*c)

namespace Shape

theorem mid (v : Shape F G H ε z d r s n p q a b c) (e : EndPoint z ε) :
    Taylor ε z G (d^2*r) (d^2*(2*n+p)) (d^2*(2*a+n^2+b)) :=
  (v.second.add (v.first.mul v.first e)).form (by unfold var₂; ring)
    (by ring) (by ring) (by ring)

theorem last (v : Shape F G H ε z d r s n p q a b c) (e : EndPoint z ε) :
    Taylor ε z H (d^3*s) (d^3*(3*r*n+3*p+q)) (d^3*(3*r*a+3*n^2+3*n*p+3*b+c)) := by
  have h := v.third.add ((v.first.mul v.second e).scale 3)
  exact (h.add ((v.first.mul v.first e).mul v.first e)).form
    (by unfold var₂ var₃; rw [map_ofNat]; ring) (by ring) (by ring) (by ring)

end Shape

end J2.DoubleSeven
