module

public import J2.Quartic.Plane
public import J2.GD.Orders

/-!
# A quadratic and a cubic over the same affine line

Let P = A t² + b t + c, Q = B t³ + e t² + f t + j and [P,Q] = J t⁴.
The coordinate T = t + b/(2A) eliminates the middle term of P. We use the
numerators of the equations in T so they also apply at the zeros of A.
-/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic
open Polynomial

variable {K : Type*} [Field K]

structure Rows (A b c B e f j : Polynomial K) (J : K) : Prop where
  source : J ≠ 0
  top : 2*A*derivative B-3*derivative A*B = C J
  one : 2*A*derivative e+b*derivative B-2*derivative A*e-3*derivative b*B = 0
  two : 2*A*derivative f+b*derivative e-derivative A*f-2*derivative b*e-3*derivative c*B = 0
  three : 2*A*derivative j+b*derivative f-derivative b*f-2*derivative c*e = 0
  four : b*derivative j-derivative c*f = 0

def H (A b c : Polynomial K) := 4*A^2*derivative c-2*A*b*derivative b+b^2*derivative A
def V (A b B e f : Polynomial K) := 4*A^2*f-4*A*b*e+3*b^2*B
def N (A b B e : Polynomial K) := 2*A*e-3*B*b

variable {A b c B e f j : Polynomial K} {J : K} {P Q : Plane K}

theorem rows (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 3) (hj : J ≠ 0)
    (he : jac P Q = MvPolynomial.C J*x K^4) :
    Rows (coeffX P 2) (coeffX P 1) (border P) (coeffX Q 3) (coeffX Q 2) (coeffX Q 1)
      (border Q) J := by
  have hs : ∀ i : ℕ, 3 < i → coeffX Q i = 0 := fun _ hi => hq.coeffX_zero (by omega)
  have ht : ∀ i : ℕ, 2 < i → coeffX P i = 0 := fun _ hi => hp.coeffX_zero (by omega)
  rw [mul_comm,← vertical_C] at he
  have h := fun i => congrArg (fun g => coeffX g i) he
  have h₄ := h 4
  have h₃ := h 3
  have h₂ := h 2
  have h₁ := h 1
  have h₀ := h 0
  simp only [coeffX_x_vertical] at h₀ h₁ h₂ h₃ h₄
  simp only [jac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,
    Finset.sum_range_zero,coeffX_dy,coeffX_dx] at h₀ h₁ h₂ h₃ h₄
  norm_num [hs,ht] at h₀ h₁ h₂ h₃ h₄
  exact ⟨hj,by linear_combination h₄,by linear_combination h₃,
    by linear_combination h₂,by linear_combination h₁,by linear_combination h₀⟩

namespace Rows
variable (h : Rows A b c B e f j J)
include h

theorem shift_zero : H A b c * V A b B e f = -C J*b^4 := by
  unfold H V
  linear_combination -16*A^4*h.four + 8*A^3*b*h.three - 4*A^2*b^2*h.two +
    2*A*b^3*h.one - b^4*h.top

theorem shift_two :
    2*A*derivative (V A b B e f) - 5*derivative A*V A b B e f - 3*B*H A b c = 6*C J*b^2 := by
  unfold H V
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,C_eq_natCast,derivative_ofNat]
  linear_combination 4*A^2*h.two - 6*A*b*h.one + 6*b^2*h.top

theorem shift_three :
    2*N A b B e*derivative A - A*derivative (N A b B e) = 2*C J*b := by
  unfold N
  simp only [derivative_sub,derivative_mul,derivative_ofNat]
  linear_combination -A*h.one + 2*b*h.top

end Rows
end J2.QuadraticCubic
