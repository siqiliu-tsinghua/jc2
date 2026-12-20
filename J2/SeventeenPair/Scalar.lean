module

public import J2.SeventeenPair.Checks

/-! # Two evaluations and two derivatives on a cubic -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

variable [CharZero K] {x y : K}

/-- The derivative of the odd part is independent of its value when a
fifth-degree coefficient is present. Eliminate both without division. -/
theorem interpolation
    (h₁ : p+q+r = -32*(a+b)^2)
    (h₂ : p+q-r = -32*(a-b)^2)
    (h₃ : 2*q+3*r = 192*(a+b)^2-64*(a+b)*(c+e))
    (h₄ : 2*q-3*r = 192*(a-b)^2-64*(a-b)*(c-e)) :
    a*(3*p+4*q+32*a*c)-(p+q+32*a^2)*(9*a-c) = 0 := by
  linear_combination (c-6*a)*(h₁+h₂)/2 + a*(h₃+h₄)/4 + b*(3*h₁-3*h₂-h₃+h₄)/4

set_option maxHeartbeats 2200000 in
theorem scalar_test {F S : K[X]}
    (ht : Test F S) (hx : S.coeff 6 ≠ 0) (hy : S.coeff 7 ≠ 0)
    (hz : z*S.coeff 6+5*(-1/8)*S.coeff 7 = 0)
    (hd : d*S.coeff 7 = -4*z*S.coeff 7-8*(-1/8)*S.coeff 8)
    (hu : F.coeff 1 = -29*u)
    (hv : 2*z+v+7*(-1/8)*u = 0)
    (hw : 12*d = 21*v+4*w)
    (hp : p = 24*F.coeff 2-11*F.coeff 1^2)
    (hq : q = -4*z*F.coeff 1+55*F.coeff 1^2/4-30*F.coeff 2)
    (ha : a = u+v+w) (hc : c = 2*v+4*w)
    (he : a*(3*p+4*q+32*a*c)-(p+q+32*a^2)*(9*a-c) = 0) : False := by
  obtain rfl : z = 5*S.coeff 7/(8*S.coeff 6) := by
    rw [eq_div_iff (by simp [hx])]
    linear_combination 8*hz
  obtain rfl : d = -4*(5*S.coeff 7/(8*S.coeff 6))+S.coeff 8/S.coeff 7 := by
    apply mul_right_cancel₀ hy
    rw [add_mul,div_mul_cancel₀ _ hy]
    linear_combination hd
  obtain rfl : u = -F.coeff 1/29 := by linear_combination hu/29
  obtain rfl : v = -2*(5*S.coeff 7/(8*S.coeff 6))+7*(-F.coeff 1/29)/8 := by
    linear_combination hv
  apply ht
  unfold obstruction
  generalize S.coeff 7 = Y, S.coeff 6 = X', S.coeff 8 = Z, F.coeff 1 = A,
    F.coeff 2 = B at *
  obtain rfl : w = 3*(-4*(5*Y/(8*X'))+Z/Y)-21*(-2*(5*Y/(8*X'))+7*(-A/29)/8)/4 := by
    linear_combination -hw/4
  subst p q a c
  convert congrArg (fun t => 29696*X'^3*Y^3*t) he using 1
  · field_simp
    ring
  simp

end J2.SeventeenPair
