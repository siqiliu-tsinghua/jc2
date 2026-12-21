module

public import J2.TwentyFour396.Raw
import J2.Approx.Nonzero
import J2.Local.Improve

/-! # Jacobian source including the scale of the threefold cover -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {J : K}

private theorem reciprocal_jac (hp : Span P 3) (hq : Span Q 4)
    (he : localJac 27 36 P Q = C J*x K^61) :
    jac (reciprocal 3 P) (reciprocal 4 Q) = C J*x K := by
  have hu : Bound (inward 0 (-1)) P 27 := hp.cap
  have hv : Bound (inward 0 (-1)) Q 36 := hq.cap
  have hh := inward_source hu hv he
  change localJac 0 0 (reciprocal 3 P) (reciprocal 4 Q) =
    C (((-1:ℤ):K)*J)*x K^2 at hh
  simp only [localJac,radial,Int.cast_zero,zero_mul,zero_sub,Int.cast_neg,Int.cast_one,
    neg_one_mul,map_neg] at hh
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  unfold jac
  linear_combination -hh

theorem raw_source (hp : Span P 3) (hq : Span Q 4)
    (he : localJac 27 36 P Q = C J*x K^61) :
    localJac 9 12 (raw 3 P) (raw 4 Q) = C J*x K^16*y K := by
  have hu : Bound (dir 3 (-1)) (reciprocal 3 P) 9 := hp.bound
  have hv : Bound (dir 3 (-1)) (reciprocal 4 Q) 12 := hq.bound
  have hh := hu.reindex_bracket hv 0 0 0
  have hj (A B : Plane K) :
      weightedEuler (dir 3 (-1)) A * pderiv 0 B - pderiv 0 A * weightedEuler (dir 3 (-1)) B =
        y K*jac A B := by
    norm_num [weightedEuler,jac]
    ring
  simp only [zero_add,Int.cast_zero,zero_mul,hj,reciprocal_jac hp hq he] at hh
  rw [show y K*(C J*x K) = monomial (idx 1 1) J by rw [monomial_pair]; simp; ring,
    reindex_term,wt_dir,idx_left,idx_right] at hh
  rw [show localJac 9 12 (raw 3 P) (raw 4 Q) = C J*(x K^16*y K^1) from hh]
  ring

theorem panel_source (hp : Span P 3) (hq : Span Q 4)
    (he : localJac 27 36 P Q = C J*x K^61) (a h D μ ν : K) :
    localJac 9 12 (panel a h D μ 3 P) (panel a h D ν 4 Q) =
      C (J*a^2*μ*ν)*x K^16*(y K+1-C h*x K-C D*x K^2) := by
  rw [panel,panel,localJac_C_mul,localJac_swap,localJac_C_mul,localJac_swap,
    localJac_subst_y,raw_source hp hq he]
  have hh : pderiv 1 (adjust a h D) = C a := by simp [adjust,x,y]
  rw [hh]
  simp only [map_mul,map_pow,subst_x,subst_y,subst_C,adjust]
  ring

end J2.TwentyFour396
