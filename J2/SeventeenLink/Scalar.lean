module

public import J2.SeventeenLink.Checks

/-! # Eliminating the coefficients of the quartic numerator -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {z a b c d e w u v r s p q t x y i j f g : K}

/-- The values and first derivatives at both light roots must be the
values of the very same quartic. -/
theorem interpolation
    (h₁ : p+q+r+s = -32*(a+b)^2)
    (h₂ : p+q-r+s = -32*(a-b)^2)
    (h₃ : 2*q+3*r+4*s = 192*(a+b)^2-64*(a+b)*(c+3*b))
    (h₄ : 2*q-3*r+4*s = 192*(a-b)^2-64*(a-b)*(c-3*b)) :
    6*a-c = 0 ∨ 4*p+2*q+320*a^2-64*a*c = 0 := by
  have hb : b*(6*a-c) = 0 := by linear_combination (3*h₁-3*h₂-h₃+h₄)/128
  rcases mul_eq_zero.mp hb with rfl|hh
  · right
    linear_combination (4*h₁+4*h₂-h₃-h₄)/2
  exact Or.inl hh

set_option maxHeartbeats 800000 in
theorem scalar_test {F S : K[X]}
    (ht : Pass F S) (hx : S.coeff 6 ≠ 0) (hy : S.coeff 7 ≠ 0)
    (hz : z*S.coeff 6+5*(-1/8)*S.coeff 7 = 0)
    (hd : d*S.coeff 7 = -4*z*S.coeff 7-8*(-1/8)*S.coeff 8)
    (hu : F.coeff 1 = -29*u)
    (hv : 2*z+v+7*(-1/8)*u = 0)
    (hw : 12*d = 21*v+4*w)
    (hp : p = 24*F.coeff 2-11*F.coeff 1^2)
    (hq : q = -4*z*F.coeff 1+55*F.coeff 1^2/4-30*F.coeff 2)
    (ha : a = u+v+w) (hc : c = 2*v+4*w)
    (he : 6*a-c = 0 ∨ 4*p+2*q+320*a^2-64*a*c = 0) : False := by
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
  obtain ⟨h₁,h₂⟩ := ht
  unfold oddRow at h₁
  unfold evenRow at h₂
  revert h₁ h₂
  generalize S.coeff 7 = Y, S.coeff 6 = X', S.coeff 8 = Z, F.coeff 1 = A,
    F.coeff 2 = B at *
  intro h₁ h₂
  obtain rfl : w = 3*(-4*(5*Y/(8*X'))+Z/Y)-21*(-2*(5*Y/(8*X'))+7*(-A/29)/8)/4 := by
    linear_combination -hw/4
  subst p q a c
  rcases he with ho|he
  · apply h₁
    convert congrArg (fun t => 464*X'*Y*t) ho using 1
    · field_simp
      ring
    simp
  apply h₂
  convert congrArg (fun t => 464*X'^2*Y^2*t) he using 1
  · field_simp
    ring
  simp

end J2.SeventeenLink
