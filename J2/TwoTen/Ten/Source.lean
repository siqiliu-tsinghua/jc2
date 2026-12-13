module

public import J2.TwoTen.Ten.Transform

/-! # Jacobian of the finite table and of its chart at Z = B -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {δ J B : K}

theorem local_zero (U V : Plane K) : localJac 0 0 U V = -x K*jac U V := by
  simp only [localJac,radial,Int.cast_zero,jac]
  ring

theorem back_jac (hp : Bound (axis 0) P 18) (hq : Bound (axis 0) Q 30)
    (hj : localJac 18 30 P Q = C (-J)*x K^46) :
    jac (back 18 P) (back 30 Q) = -C J*x K := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  rw [back,back,he]
  rw [he] at hp hq
  have ht := inward_source hp hq hj
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  norm_num
  linear_combination ht

theorem middle_jac (hp : Box P 18 6 δ) (hq : Box Q 30 10 δ)
    (hj : localJac 18 30 P Q = C (-J)*x K^46) :
    localJac 18 30 (middle 18 P) (middle 30 Q) = C J*(x K^49*y K) := by
  have ht := reindex_mixed hp.mixed_bound hq.mixed_bound
  rw [back_jac hp.side hq.side hj,show -((1:ℤ):Plane K)*y K*(-C J*x K) =
      monomial (idx 1 1) J by simp [monomial_pair]; ring,
    reindex_term,wt_mixed,idx_left,idx_right] at ht
  norm_num at ht
  exact ht

theorem chart_jac (hp : Box P 18 6 δ) (hq : Box Q 30 10 δ)
    (hj : localJac 18 30 P Q = C (-J)*x K^46) :
    jac (chart 18 δ P) (chart 30 δ Q) = -C J*x K*(C δ+x K*y K) := by
  have hu : localJac 18 30 (center δ (middle 18 P)) (center δ (middle 30 Q)) =
      C J*(x K^49*y K^1) + C (J*δ)*(x K^49*y K^0) := by
    rw [center,localJac_subst_y,middle_jac hp hq hj]
    simp [y]
    ring
  have ht := reindex_inward hp.low hq.low 18 30
  rw [Int.cast_one,one_mul,one_mul,one_mul,hu,map_add,reindex_xy,reindex_xy] at ht
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  norm_num [chart]
  linear_combination ht

def atZ (E : ℕ) (B : K) (U : Plane K) := reindex (axis 1) E 0 (center B U)

def rhs (J δ B : K) : Plane K :=
  C J*y K*((1+C B*x K)*y K+C δ*x K)

theorem atZ_jac (hp : Bound (axis 1) U 18) (hq : Bound (axis 1) V 30)
    (hj : jac U V = -C J*x K*(C δ+x K*y K)) (B : K) :
    localJac 18 30 (atZ 18 B U) (atZ 30 B V) = x K^46*rhs J δ B := by
  have he : axis 1 = mixed 1 0 := by funext i; fin_cases i <;> norm_num [axis]
  have hc {R : ℤ} {U : Plane K} (h : Bound (axis 1) U R) : Bound (mixed 1 0) (center B U) R := by
    rw [← he]
    exact h.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))
  have ht := reindex_mixed (hc hp) (hc hq)
  have hu : -((1:ℤ):Plane K)*y K*jac (center B U) (center B V) =
      monomial (idx 2 2) J+monomial (idx 2 1) (J*B)+monomial (idx 1 1) (J*δ) := by
    rw [center,jac_subst,hj]
    simp [jac,x,y,monomial_pair]
    ring
  rw [hu,map_add,map_add,reindex_term,reindex_term,reindex_term,wt_mixed,
    wt_mixed,wt_mixed] at ht
  norm_num at ht
  norm_num [atZ,he,ht,rhs]
  ring

end J2.TwoTen.Ten
