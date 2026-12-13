module

public import J2.TwoTwenty.Support
public import J2.TwoTen.Ten.HeavyFace

/-! # Jacobian source in the chart t = x(δ + xV) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open MvPolynomial Residue TwoTen.Ten

variable {K : Type*} [Field K] {P Q R : Plane K} {E F r s : ℕ} {δ z J : K}

theorem back_jac (hp : Bound (axis 0) P E) (hq : Bound (axis 0) Q F) (hs : E+F = 35)
    (hj : localJac E F P Q = C J*x K^31) :
    jac (back E P) (back F Q) = C J*x K^3 := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  rw [back,back,he]
  rw [he] at hp hq
  have ht := inward_source hp hq hj
  rw [← Nat.cast_add,hs] at ht
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  linear_combination ht

theorem middle_jac (hp : Box P E r δ) (hq : Box Q F s δ) (hs : E+F = 35)
    (hj : localJac E F P Q = C J*x K^31) :
    localJac E F (middle E P) (middle F Q) = C (-J)*(x K^38*y K^3) := by
  have ht := reindex_mixed hp.mixed_bound hq.mixed_bound
  rw [back_jac hp.side hq.side hs hj,show -((1:ℤ):Plane K)*y K*(C J*x K^3) =
      monomial (idx 3 1) (-J) by simp [monomial_pair]; ring,
    reindex_term,wt_mixed,idx_left,idx_right,← Nat.cast_add,hs] at ht
  norm_num at ht
  simpa only [map_neg, neg_mul, middle] using ht

theorem chart_jac (hp : Box P E r δ) (hq : Box Q F s δ) (hs : E+F = 35)
    (hj : localJac E F P Q = C J*x K^31) :
    jac (chart E δ P) (chart F δ Q) = C J*x K^3*(C δ+x K*y K)^3 := by
  have h₃ : C (3:K) = (3:Plane K) := map_ofNat C _
  have hu : localJac E F (center δ (middle E P)) (center δ (middle F Q)) =
      C (-J)*(x K^38*y K^3) + C (-3*J*δ)*(x K^38*y K^2) +
        C (-3*J*δ^2)*(x K^38*y K^1) + C (-J*δ^3)*(x K^38*y K^0) := by
    rw [center,localJac_subst_y,middle_jac hp hq hs hj]
    simp [y,h₃]
    ring
  have ht := reindex_inward hp.low hq.low E F
  rw [Int.cast_one,one_mul,one_mul,one_mul,hu,map_add,map_add,map_add,
    reindex_xy,reindex_xy,reindex_xy,reindex_xy,← neg_add,← Nat.cast_add,hs] at ht
  norm_num at ht
  rw [local_zero] at ht
  apply mul_left_cancel₀ (neg_ne_zero.mpr (X_ne_zero (0:Fin 2) : x K ≠ 0))
  unfold chart
  rw [h₃] at ht
  linear_combination ht

theorem reversed_source (hp : Bound (axis 0) P r) (hq : Bound (axis 0) Q s) (hs : r+s = 7)
    (hj : jac P Q = C J*x K^3*(C δ+x K*y K)^3) :
    localJac r s (back r P) (back s Q) = C J*(y K+C δ*x K)^3 := by
  have he : axis 0 = inward 0 (-1) := by funext i; fin_cases i <;> norm_num [axis]
  rw [back,back,he]
  rw [he] at hp hq
  have ht := reindex_inward hp hq 0 0
  have h₃ : C (3:K) = (3:Plane K) := map_ofNat C _
  have hx : ((-1:ℤ):Plane K)*localJac 0 0 P Q =
      C J*(x K^7*y K^3) + C (3*J*δ)*(x K^6*y K^2) +
        C (3*J*δ^2)*(x K^5*y K^1) + C (J*δ^3)*(x K^4*y K^0) := by
    rw [local_zero,hj]
    simp [h₃]
    ring
  rw [mul_zero,zero_add,zero_add,hx,map_add,map_add,map_add,
    reindex_xy,reindex_xy,reindex_xy,reindex_xy,← Nat.cast_add,hs] at ht
  norm_num at ht
  rw [ht,h₃]
  ring

end J2.TwoTwenty
