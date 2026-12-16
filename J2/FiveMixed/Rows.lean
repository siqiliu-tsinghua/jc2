module

public import J2.FiveMixed.Mother

/-! # Two-step recurrence for the position and first-correction equations -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

/-- The first ten coefficients of
    (1−aX)^(p/d) (1−bX)^(q/d), with an arbitrary common scale. -/
structure Rows (d p q : ℕ) (a b : K) (t : ℕ → K) : Prop where
  first : d*t 1+(p*a+q*b)*t 0 = 0
  step : ∀ i : ℕ, i ≤ 8 →
    d*(i+2:K)*t (i+2) +
    (((p:K)-d*(i+1:K))*a+((q:K)-d*(i+1:K))*b)*t (i+1) +
    (d*(i:K)-p-q)*a*b*t i = 0

open Mother

def clockOp (a b : K) (T : K[X]) :=
  2*GD.radial T+C a*X*(5*T-2*GD.radial T)+C b*X*(12*T-2*GD.radial T)+
    C (a*b)*X^2*(2*GD.radial T-17*T)

omit [IsAlgClosed K] [CharZero K] in
theorem equation (a b : K) (T : K[X]) :
    theta 2 4 (rev a^5*rev b^12) T =
      (-(2:K[X])*rev a^4*rev b^11)*clockOp a b T := by
  have hr (u : K) : derivative (rev u) = -C u := by simp [rev]
  rw [theta_eq,derivative_mul,derivative_pow,derivative_pow,hr,hr]
  have he (U V : K[X]) : X*(2*T*(5*U^4*(-C a)*V^12+U^5*(12*V^11*(-C b)))-
      4*(U^5*V^12)*derivative T) =
      (-(2:K[X])*U^4*V^11)*(2*U*V*GD.radial T+X*(5*C a*V+12*U*C b)*T) := by
    unfold GD.radial; ring
  rw [show 5-1 = 4 by rfl,show 12-1 = 11 by rfl]
  push_cast
  rw [map_ofNat,map_ofNat,he]
  congr 1
  rw [clockOp,rev,rev,map_mul]
  ring

omit [IsAlgClosed K] in
theorem of_jet (h : Jet 2 4 11 (rev a^5*rev b^12) T) :
    Rows 2 5 12 a b T.coeff := by
  have hd := h.theta_eq
  rw [equation,xpow_cancel (by simp [rev])] at hd
  have hh := X_pow_dvd_iff.mp hd
  constructor
  · have ht := hh 1 (by decide)
    simp only [clockOp,coeff_add,coeff_ofNat_mul] at ht
    simp only [mul_assoc (C _),coeff_C_mul,coeff_X_mul,coeff_X_pow_mul',ite_false,
      Nat.not_ofNat_le_one,coeff_sub,coeff_ofNat_mul,radial_coeff] at ht
    norm_num at ht ⊢
    linear_combination ht
  intro i hi
  have ht := hh (i+2) (by omega)
  simp only [clockOp,coeff_add,coeff_ofNat_mul,mul_assoc (C _),coeff_C_mul,
    coeff_X_mul,coeff_X_pow_mul,coeff_sub,radial_coeff] at ht
  push_cast at ht ⊢
  linear_combination ht

end J2.FiveMixed
