module

public import J2.Coefficients.Translation

/-! # Third coefficient under a shear, retaining the cubic translation term -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {u : Polynomial K}

theorem translateY_third (hu : u.eval 0 = 0) (P : Plane K) :
    6*coeffX (translateY u P) 3 =
      6*coeffX P 3 + 6*C (u.coeff 1)*derivative (coeffX P 2) +
      6*C (u.coeff 2)*derivative (coeffX P 1) +
      3*C (u.coeff 1)^2*derivative (derivative (coeffX P 1)) +
      6*C (u.coeff 1)*C (u.coeff 2)*derivative (derivative (border P)) +
      C (u.coeff 1)^3*derivative (derivative (derivative (border P))) +
      6*C (u.coeff 3)*derivative (border P) := by
  have hh := congrArg border (congrArg (MvPolynomial.pderiv 0)
    (congrArg (MvPolynomial.pderiv 0) (translateY_dx u P)))
  conv_rhs at hh =>
    simp only [map_add,MvPolynomial.pderiv_mul,translateY_dx,along_dx,map_mul]
  simp only [translateY_border hu,border_dx,border_dy,border_along,coeffX_dx,coeffX_dy,
    ← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  norm_num [map_ofNat,derivative_mul] at hh
  linear_combination hh

end J2
