module

public import J2.Quartic.Balance

/-! # Comparing the seven coefficients in the remainder equation -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B : Polynomial K}
  {a b c d e f g t m n p q J : K}

theorem expand (a b c d e f g t m n p q : K) :
    balance (quartic a b c) (cubic d e f g) (quad (d^2) (2*d*e) t) (cubic m n p q) =
      C (13*m)*X^6 + C (14*n)*X^5 + C (5*a*m-5*d^3+15*p)*X^4 +
      C (6*a*n+b*m-16*d^2*e+16*q)*X^3 +
      C (7*a*p+2*b*n-3*c*m+d^2*f-8*d*e^2-9*d*t)*X^2 +
      C (8*a*q+3*b*p-2*c*n+4*d^2*g-2*d*e*f-6*e*t)*X +
      C (4*b*q-c*p+4*d*e*g-3*f*t) := by
  norm_num [balance,quartic,cubic,quad,derivative_mul,derivative_pow,map_ofNat]
  ring

structure Rows (a b c d e f g t : K) : Prop where
  m : 2*d*g+2*e*f-2*a*d*e-b*d^2 = 0
  n : f^2+2*e*g-a*t-2*b*d*e-c*d^2 = 0
  p : 3*(2*f*g-b*t-2*c*d*e) = d^3
  q : g^2-c*t = d^2*e
  low : 7*a*d^3+3*d^2*f-24*d*e^2-27*d*t = 0
  next : 8*a*d^2*e+b*d^3+4*d^2*g-2*d*e*f-6*e*t = 0
  unit : 12*b*d^2*e-c*d^3+12*d*e*g-9*f*t ≠ 0

variable [CharZero K]

set_option maxHeartbeats 900000 in
theorem compare (hj : J ≠ 0)
    (he : 6*balance (quartic a b c) (cubic d e f g) (quad (d^2) (2*d*e) t)
      (cubic m n p q) = 2*C J) :
    m = 0 ∧ n = 0 ∧ 3*p = d^3 ∧ q = d^2*e ∧
    7*a*d^3+3*d^2*f-24*d*e^2-27*d*t = 0 ∧
    8*a*d^2*e+b*d^3+4*d^2*g-2*d*e*f-6*e*t = 0 ∧
    12*b*d^2*e-c*d^3+12*d*e*g-9*f*t ≠ 0 := by
  rw [expand] at he
  have h := fun i => congrArg (fun z : Polynomial K => z.coeff i) he
  have h₆ := h 6
  have h₅ := h 5
  have h₄ := h 4
  have h₃ := h 3
  have h₂ := h 2
  have h₁ := h 1
  have h₀ := h 0
  norm_num only [coeff_ofNat_mul,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,ite_true,ite_false] at h₆ h₅ h₄ h₃ h₂ h₁ h₀
  have hm : m = 0 := by linear_combination h₆/78
  have hn : n = 0 := by linear_combination h₅/84
  subst m n
  have hp : 3*p = d^3 := by linear_combination h₄/30
  have hq : q = d^2*e := by linear_combination h₃/96
  refine ⟨rfl,rfl,hp,hq,?_,?_,?_⟩
  · linear_combination h₂/2-7*a*hp
  · linear_combination h₁/6-8*a*hq-b*hp
  · intro hz
    apply hj
    linear_combination -h₀/2+12*b*hq-c*hp+hz

theorem Terminal.rows (h : Terminal A B J)
    (hf : A = quartic a b c ^ 2 + 2*cubic d e f g) :
    Rows a b c d e f g (e^2+2*d*f-a*d^2) := by
  obtain ⟨hs,hs'⟩ := quartic_form a b c
  have he := h.balance hs hs' (cubic_degree d e f g) (quad_degree _ _ _) (cubic_degree _ _ _ _)
    hf (division a b c d e f g _ rfl)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := compare h.j he
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end J2.Quartic
