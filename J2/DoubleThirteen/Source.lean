module

public import J2.DoubleThirteen.Faces

/-! # The same Jacobian gives a quadratic source and the reverse order bound -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Residue
open Polynomial (natDegree_C_mul natDegree_X_pow)
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Octuple380 (curve)
open MvPolynomial

variable {d₀ e₀ : K}

theorem basic (hj : jac U V = C J*(x K+curve d₀ b e₀ (y K))) :
    localJac 0 0 U V = C (-(J*d₀))*(x K^1*y K^2) +
      C (2*J*d₀*b)*(x K^1*y K^1) - C (J*(d₀*b^2+e₀))*(x K^1*y K^0) -
      C J*(x K^2*y K^0) := by
  simp only [localJac,radial,Int.cast_zero,zero_mul,map_mul,map_add,map_pow,map_neg,
    map_ofNat]
  simp only [jac,curve] at hj
  linear_combination -x K*hj

theorem positive (hp : Bound side U 4) (hq : Bound side V 6)
    (hj : jac U V = C J*(x K+curve d₀ b e₀ (y K))) :
    border (localJac 4 6 (front 4 U) (front 6 V)) =
      Polynomial.C (-(2*J*d₀))*Polynomial.X^2 := by
  have hw : side = inward (-4) 2 := by simp [side,inward]
  rw [hw] at hp hq
  have ht := reindex_inward hp hq 0 0
  rw [← hw,basic hj,reindex_int_mul,mul_zero,zero_add,zero_add] at ht
  change localJac 4 6 (front 4 U) (front 6 V) = (↑(2:ℤ):Plane K)*reindex side 6 1 _ at ht
  rw [ht,map_sub (reindex ..),map_sub (reindex ..),map_add (reindex ..),
    reindex_xy,reindex_xy,reindex_xy,reindex_xy]
  norm_num [side,map_ofNat]
  ring

theorem reverse (hp : Bound outer U 66) (hq : Bound outer V 99)
    (hj : jac U V = C J*(x K+curve d₀ b e₀ (y K))) :
    Moment.Order (rear 66 U) (rear 99 V) 66 99 5 := by
  have hw : outer = inward (-1) (-2) := by simp [outer,inward]
  rw [hw] at hp hq
  have ht := reindex_inward hp hq 0 0
  rw [← hw,basic hj,reindex_int_mul,mul_zero,zero_add,zero_add] at ht
  change localJac 66 99 (rear 66 U) (rear 99 V) = (↑(-2:ℤ):Plane K)*reindex outer 164 1 _ at ht
  change x K^160 ∣ localJac 66 99 (rear 66 U) (rear 99 V)
  rw [ht,map_sub (reindex ..),map_sub (reindex ..),map_add (reindex ..),
    reindex_xy,reindex_xy,reindex_xy,reindex_xy]
  refine dvd_mul_of_dvd_right (dvd_sub (dvd_sub (dvd_add ?_ ?_) ?_) ?_) _
  all_goals
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    exact pow_dvd_pow _ (by decide)

variable [CharZero K]

theorem angle (hp : Bound side U 4) (hq : Bound side V 6)
    (hj : jac U V = C J*(x K+curve d₀ b e₀ (y K))) (hn : J ≠ 0) (hd : d₀ ≠ 0) :
    (GD.theta 3 2 (border (front 4 U)) (border (front 6 V))).natDegree = 3 := by
  have h := positive hp hq hj
  rw [border_localJac] at h
  have he : GD.theta 3 2 (border (front 4 U)) (border (front 6 V)) =
      Polynomial.C (J*d₀)*Polynomial.X^3 := by
    rw [GD.theta_eq]
    norm_num [map_ofNat] at h ⊢
    apply mul_left_cancel₀ (by norm_num : (2:Polynomial K) ≠ 0)
    linear_combination -Polynomial.X*h
  rw [he,natDegree_C_mul (mul_ne_zero hn hd),natDegree_X_pow]

end J2.DoubleThirteen
