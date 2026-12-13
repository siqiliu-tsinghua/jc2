module

public import J2.ThreeFives.Middle

/-! # The source in the coordinates at the positive corner -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K}

def line (a c : K) := y K+C a*x K+C c
def skew (a c : K) (P : Plane K) := subst (line a c) (x K) P
def source (d : K) := x K*(x K*y K+C d)

theorem skew_degree (a c : K) (hb : Bound ordinary P E) : Bound ordinary (skew a c P) E :=
  hb.subst (((bound_y K _).add ((bound_x _ _).C_mul a)).add ((bound_C _ _).mono (by decide)))
    (bound_x _ _)

theorem skew_jac (a c : K) (h : jac P Q = C J*source d) :
    jac (skew a c P) (skew a c Q) = -C J*line a c*(line a c*x K+C d) := by
  have he : jac (line a c) (x K) = -1 := by simp [line,jac,x,y]
  rw [skew,skew,jac_subst,h,he,source]
  simp only [map_mul,map_add,subst_C,subst_x,subst_y]
  ring

namespace Frame
variable [CharZero K] (h : Frame P Q r s L d z t J) (hrs : r+s = 7)
include h hrs

theorem middle_jac :
    localJac (↑(r*8:ℕ)) (↑(s*8:ℕ)) (middle (r*8) P) (middle (s*8) Q) =
      C (-(J/3))*(x K^57*y K) := by
  have ht := reindex_mixed h.left.mixed_bound h.right.mixed_bound
  rw [h.old_jac hrs,show -((1:ℤ):Plane K)*y K*(C (J/3)*x K) =
      monomial (idx 1 1) (-(J/3)) by simp [monomial_pair]; ring,
    show (↑(r*8:ℕ):ℤ)+↑(s*8:ℕ)+1 = 57 by omega,
    reindex_term,wt_mixed,idx_left,idx_right] at ht
  simpa [middle] using ht

theorem chart_jac :
    jac (chart (r*8) d P) (chart (s*8) d Q) = C (J/3)*source d := by
  have hu : localJac (↑(r*8:ℕ)) (↑(s*8:ℕ)) (center d (middle (r*8) P)) (center d (middle (s*8) Q)) =
      C (-(J/3))*(x K^57*y K^1) + C (-(J/3)*d)*(x K^57*y K^0) := by
    rw [center,localJac_subst_y,h.middle_jac hrs]
    simp [y]
    ring
  have ht := reindex_inward h.left.lower h.right.lower (↑(r*8:ℕ)) (↑(s*8:ℕ))
  rw [Int.cast_one,one_mul,one_mul,one_mul,add_neg_cancel,add_neg_cancel,hu,map_add,
    show -(↑(r*8:ℕ):ℤ)+ -↑(s*8:ℕ)+1 = -55 by omega,reindex_xy,reindex_xy] at ht
  change localJac 0 0 (chart (r*8) d P) (chart (s*8) d Q) = _ at ht
  norm_num at ht
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  simp only [jac,localJac,radial,Int.cast_zero,source] at ht ⊢
  linear_combination -ht

end Frame

end J2.ThreeFives
