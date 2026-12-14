module

public import J2.TwoFiftyTwo.Twenty.Support
public import J2.TwoTen.Ten.Source

/-! # Both Jacobian equations after the quadratic change of variables -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open MvPolynomial Residue
open TwoTen.Ten (Box back middle chart atZ rhs local_zero)

variable {K : Type*} [Field K] {P Q U V : Plane K} {δ J B : K}

theorem back_jac (hp : Bound (axis 0) P 24) (hq : Bound (axis 0) Q 36)
    (hj : localJac 24 36 P Q = C (-J)*x K^58) :
    jac (back 24 P) (back 36 Q) = -C J*x K := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  rw [back,back,he]
  rw [he] at hp hq
  have ht := inward_source hp hq hj
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  norm_num
  linear_combination ht

theorem middle_jac (hp : Box P 24 8 δ) (hq : Box Q 36 12 δ)
    (hj : localJac 24 36 P Q = C (-J)*x K^58) :
    localJac 24 36 (middle 24 P) (middle 36 Q) = C J*(x K^61*y K) := by
  have ht := reindex_mixed hp.mixed_bound hq.mixed_bound
  rw [back_jac hp.side hq.side hj,show -((1:ℤ):Plane K)*y K*(-C J*x K) =
      monomial (idx 1 1) J by simp [monomial_pair]; ring,
    reindex_term,wt_mixed,idx_left,idx_right] at ht
  norm_num at ht
  exact ht

theorem chart_jac (hp : Box P 24 8 δ) (hq : Box Q 36 12 δ)
    (hj : localJac 24 36 P Q = C (-J)*x K^58) :
    jac (chart 24 δ P) (chart 36 δ Q) = -C J*x K*(C δ+x K*y K) := by
  have hu : localJac 24 36 (center δ (middle 24 P)) (center δ (middle 36 Q)) =
      C J*(x K^61*y K^1) + C (J*δ)*(x K^61*y K^0) := by
    rw [center,localJac_subst_y,middle_jac hp hq hj]
    simp [y]
    ring
  have ht := reindex_inward hp.low hq.low 24 36
  rw [Int.cast_one,one_mul,one_mul,one_mul,hu,map_add,reindex_xy,reindex_xy] at ht
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  norm_num [chart]
  linear_combination ht

theorem atZ_jac (hp : Bound (axis 1) U 24) (hq : Bound (axis 1) V 36)
    (hj : jac U V = -C J*x K*(C δ+x K*y K)) (B : K) :
    localJac 24 36 (atZ 24 B U) (atZ 36 B V) = x K^58*rhs J δ B := by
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

theorem return_jac (hp : Bound (axis 0) P 8) (hq : Bound (axis 0) Q 12)
    (hj : jac P Q = -C J*x K*(C δ+x K*y K)) :
    localJac 8 12 (back 8 P) (back 12 Q) = x K^17*(-C J*(y K+C δ*x K)) := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  rw [back,back,he]
  rw [he] at hp hq
  have ht := reindex_inward hp hq 0 0
  have hx : ((-1:ℤ):Plane K)*localJac 0 0 P Q =
      C (-J)*(x K^3*y K^1) + C (-J*δ)*(x K^2*y K^0) := by
    rw [local_zero,hj]
    simp
    ring
  rw [mul_zero,zero_add,zero_add,hx,map_add,reindex_xy,reindex_xy] at ht
  norm_num at ht ⊢
  rw [ht]
  ring

end J2.TwoFiftyTwo.Twenty
