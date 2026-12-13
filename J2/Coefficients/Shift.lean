module

public import J2.Coefficients.Slice

/-! # Leading two coefficients under a polynomial translation of Y -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m n : ℕ}

theorem Bound.drop_slice (h : Bound (axis 1) P m) (hz : slice P m = 0) :
    Bound (axis 1) P ((m:ℤ)-1) := by
  apply horizontal_bound
  intro j hj
  rcases (show m ≤ j by omega).eq_or_lt with he|hl
  · rwa [← he]
  · exact h.slice_zero (by omega)

theorem Bound.slice_pow (h : Bound (axis 1) P m) (n : ℕ) :
    slice (P^n) (n*m) = slice P m ^ n := by
  induction n with
  | zero => simpa using slice_y_pow (K := K) 0 0
  | succ n ih =>
    have ht := h.pow n
    rw [← Nat.cast_mul] at ht
    rw [pow_succ,Nat.succ_mul,ht.slice_mul h,ih,pow_succ]

theorem bound_y_pow (K : Type*) [Field K] (m : ℕ) :
    Bound (axis 1) (y K^m) m :=
  ((bound_y K (axis 1)).pow m).mono (by simp [axis])

theorem slice_y_mul (P : Plane K) (m : ℕ) :
    slice (y K*P) (m+1) = slice P m := by
  rw [slice_mul,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [show slice (y K) 1 = 1 from by simpa using slice_y_pow (K := K) 1 1]
  · intro b _ hb
    have ht : slice (y K) b = 0 := by simpa [Ne.symm hb] using slice_y_pow (K := K) 1 b
    rw [ht,zero_mul]

def moveY (G : Polynomial K) : Plane K := y K-along G

theorem bound_moveY (G : Polynomial K) : Bound (axis 1) (moveY G) 1 :=
  (bound_y _ _).sub ((along_bound G).mono (by decide))

theorem slice_moveY (G : Polynomial K) : slice (moveY G) 1 = 1 := by
  rw [moveY,slice_sub,slice_along,ite_eq_right (by decide),sub_zero]
  simpa using slice_y_pow (K := K) 1 1

theorem slice_moveY_pow (G : Polynomial K) (m : ℕ) : slice (moveY G^m) m = 1 := by
  simpa [slice_moveY] using (Bound.slice_pow (m := 1) (bound_moveY G) m)

theorem slice_moveY_next (G : Polynomial K) (m : ℕ) :
    slice (moveY G^(m+1)) m = -(m+1:Polynomial K)*G := by
  induction m with
  | zero =>
    have ht : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
    simp [moveY,slice_sub,ht,slice_along]
  | succ m ih =>
    rw [pow_succ',show moveY G * _ = y K*moveY G^(m+1) - along G*moveY G^(m+1) by
      exact sub_mul (y K) (along G) _,slice_sub,slice_y_mul,slice_along_mul,ih,slice_moveY_pow]
    push_cast; ring

theorem Bound.slice_moveY (hp : Bound (axis 1) P m) (G : Polynomial K) :
    slice (J2.subst (x K) (J2.moveY G) P) m = slice P m := by
  have hx : IsWeightedHomogeneous (axis 1) (x K) (axis 1 0) :=
    isWeightedHomogeneous_X K _ _
  have hy : IsWeightedHomogeneous (axis 1) (y K) (axis 1 1) :=
    isWeightedHomogeneous_X K _ _
  rw [slice,stripe,hp.face_subst (bound_x _ _) (bound_moveY G),hx.weightedHomogeneousComponent_same,
    moveY,map_sub,hy.weightedHomogeneousComponent_same,(along_bound G).face_zero (by decide),
    sub_zero,subst_id]
  rfl

theorem Bound.slice_moveY_next (hp : Bound (axis 1) P (↑(m+1 : ℕ))) (hs : slice P (m+1) = 1)
    (G : Polynomial K) :
    slice (J2.subst (x K) (moveY G) P) m = slice P m-(m+1:Polynomial K)*G := by
  have ht := (hp.sub (bound_y_pow _ _)).drop_slice (by rw [slice_sub,hs,slice_y_pow]; simp)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at ht
  have he := ht.slice_moveY G
  rw [map_sub,map_pow,subst_y,slice_sub,slice_sub,J2.slice_moveY_next,slice_y_pow,
    ite_eq_right (by omega)] at he
  linear_combination he

theorem moveY_source {E F : ℤ} {J : K} {i j : ℕ}
    (h : localJac E F P Q = C J*(x K^i*y K^j)) (G : Polynomial K) :
    localJac E F (J2.subst (x K) (moveY G) P) (J2.subst (x K) (moveY G) Q) =
      C J * (x K^i*moveY G^j) := by
  rw [localJac_subst_y,h,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    show pderiv 1 (moveY G) = 1 by rw [moveY,map_sub,along_dy,sub_zero]; exact pderiv_X_self _,
    mul_one]

end J2
