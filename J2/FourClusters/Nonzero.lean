module

public import J2.FourClusters.Ratio

/-! # Elimination for the nonzero constant term, including repeated factors -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

variable {p q k o : K}

namespace LowerRows

/-- After clearing z−1 the fourth row fixes the constant term, the
third row splits into two linear factors, and the second tests both. -/
def fourthRow (z a b : K) :=
  (z-1)*(24*a^2-20*a*b+b^2)-8*a*b*z

def secondRow (z a b : K) :=
  fourthRow z a b*((10*a+b)*(1+3*z^2)-(36*a+4*b)*z)-4*a*b^2*z^2*(z-1)

variable [CharZero K]

omit [CharZero K] in
theorem scale_second (h : secondRow z a b = 0) (c : K) : secondRow z (a*c) (b*c) = 0 := by
  unfold secondRow fourthRow at *
  linear_combination c^3*h

theorem forbidden (hz : Ratio z) (hp : p ≠ 0) (he : secondRow z (p^2) q = 0)
    (hf : (6*p^2*(z-1)+q*(3-5*z))*(4*p^2*(3*z-2)+q*(1-z)) = 0) : False := by
  have hn := mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hp) (pow_ne_zero 2 hz.one))
    (pow_ne_zero 2 hz.distinct)
  rcases mul_eq_zero.mp hf with h|h
  · have ht := scale_second he (5*z-3)
    rw [show q*(5*z-3) = 6*p^2*(z-1) by linear_combination -h] at ht
    unfold secondRow fourthRow at ht
    apply hn
    linear_combination -ht/48
  have ht := scale_second he (z-1)
  rw [show q*(z-1) = 4*p^2*(3*z-2) by linear_combination -h] at ht
  unfold secondRow fourthRow at ht
  apply hn
  linear_combination -ht/16

theorem nonzero (h : LowerRows p q a k z v w) (hz : Ratio z) (hk : k ≠ 0) : False := by
  have h₁ : v*z = 2*a := mul_right_cancel₀ hk h.first
  have hg : a*(z-1) = -2*p*q*z := by linear_combination (h₁-z*h.fifth)/2
  have h₄ : k*(z-1)^3 = z*fourthRow z (p^2) q := by
    unfold fourthRow
    linear_combination (z-1)*(z*h.fourth-h.constant-8*p*z*h.fifth)+4*p*z*hg
  have h₃ : 2*p*k*(3*z-2)*(z-1)+(10*p^2+q-(18*p^2+2*q)*z)*a = 0 := by
    linear_combination (z*h.third-8*p*h.constant-(10*p^2+q)*h₁)/2
  have h₂ : k*((10*p^2+q)*(1+3*z^2)-(36*p^2+4*q)*z) = z*a^2 := by
    linear_combination z*h.second-(10*p^2+q)*h.constant
  by_cases hp : p = 0
  · subst p
    have hn : a = 0 := (mul_eq_zero.mp (show a*(z-1) = 0 by simpa using hg)).resolve_right hz.one
    subst a
    have hv : k*((3*z-1)*(z-1))*q = 0 := by linear_combination h₂
    obtain rfl := (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hk (mul_ne_zero hz.third hz.one))
    exact mul_ne_zero hk (pow_ne_zero 3 hz.one) (by simpa [fourthRow] using h₄)
  apply forbidden (q := q) hz hp
  · apply mul_left_cancel₀ hz.ne
    unfold secondRow
    linear_combination (z-1)^3*h₂-((10*p^2+q)*(1+3*z^2)-(36*p^2+4*q)*z)*h₄+
      z*(z-1)*(a*(z-1)-2*p*q*z)*hg
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:K) ≠ 0) hp) hz.ne)
  unfold fourthRow at h₄
  linear_combination (z-1)^2*h₃-2*p*(3*z-2)*h₄-
    (10*p^2+q-(18*p^2+2*q)*z)*(z-1)*hg

end LowerRows

end J2.FourClusters
