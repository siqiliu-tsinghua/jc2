module

public import J2.Quartic.Plane
public import J2.Coefficients.Scale
public import J2.TwoRoots.Bracket

/-! # The first three X-coefficients after a polynomial translation in Y -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {u : Polynomial K} {n : ℕ}

def translateY (u : Polynomial K) := subst (x K) (y K+along u)

theorem Bound.translateY (h : Bound (axis 1) P n) (u : Polynomial K) :
    Bound (axis 1) (J2.translateY u P) n :=
  h.subst (bound_x K _) ((bound_y K _).add ((along_bound u).mono (by decide)))

theorem Bound.translateY_top (h : Bound (axis 1) P n) (u : Polynomial K) :
    slice (J2.translateY u P) n = slice P n := by
  have he := h.face_subst (bound_x K _) ((bound_y K _).add ((along_bound u).mono (by decide)))
  rw [map_add,(along_bound u).face_zero (by decide),add_zero,
    (isWeightedHomogeneous_X K (axis 1) 0).weightedHomogeneousComponent_same,
    (isWeightedHomogeneous_X K (axis 1) 1).weightedHomogeneousComponent_same,subst_id] at he
  ext i
  have hh := congrArg (fun p : Plane K => p.coeff (idx i n)) he
  rw [slice_coeff,slice_coeff,entry,entry]
  simpa only [coeff_face,wt_axis,idx_right,ite_true,J2.translateY] using hh

theorem Bound.horizontal_degree (h : Bound (axis 1) P n) (i : ℕ) :
    (coeffX P i).natDegree ≤ n := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff,← slice_coeff,h.slice_zero (by omega),Polynomial.coeff_zero]

theorem translateY_border (hu : u.eval 0 = 0) (P : Plane K) :
    border (translateY u P) = border P := by
  rw [translateY,border_subst,map_add,border_y,border_along,hu,map_zero,add_zero,Polynomial.comp_X]

theorem translateY_dx (u : Polynomial K) (P : Plane K) :
    pderiv 0 (translateY u P) = translateY u (pderiv 0 P) +
      translateY u (pderiv 1 P) * along (Polynomial.derivative u) := by
  rw [translateY,pderiv_subst,map_add,along_dx]
  simp [x,y]

open Polynomial

theorem translateY_first (hu : u.eval 0 = 0) (P : Plane K) :
    coeffX (translateY u P) 1 = coeffX P 1 + Polynomial.C (u.coeff 1)*derivative (border P) := by
  rw [← border_dx,translateY_dx,map_add,map_mul,translateY_border hu,translateY_border hu,
    border_dx,border_dy,border_along,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp [mul_comm]

theorem translateY_second (hu : u.eval 0 = 0) (P : Plane K) :
    2*coeffX (translateY u P) 2 = 2*coeffX P 2 +
      2*Polynomial.C (u.coeff 1)*derivative (coeffX P 1) +
      2*Polynomial.C (u.coeff 2)*derivative (border P) +
      Polynomial.C (u.coeff 1)^2*derivative (derivative (border P)) := by
  have hh := congrArg border (congrArg (pderiv 0) (translateY_dx u P))
  rw [border_dx,coeffX_dx,map_add,pderiv_mul,along_dx,map_add,map_add,
    map_mul,map_mul,border_dx,border_dx,translateY_first hu,translateY_first hu,
    coeffX_dx,coeffX_dy,translateY_border hu,border_dy,border_dx,border_along,border_along] at hh
  simp only [← coeff_zero_eq_eval_zero,coeff_derivative] at hh
  norm_num [map_ofNat] at hh
  linear_combination hh

end J2
