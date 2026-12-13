module

public import J2.Basic

/-! # Algebraic chain rule and coordinate changes -/

@[expose] public section
noncomputable section
open MvPolynomial Function

namespace J2

variable {K : Type*} [CommRing K]

@[simp] theorem jac_self (P : Plane K) : jac P P = 0 := by unfold jac; ring

theorem jac_swap (P Q : Plane K) : jac Q P = -jac P Q := by unfold jac; ring

@[simp] theorem jac_x (Q : Plane K) : jac (x K) Q = pderiv 1 Q := by
  simp [jac, x]

@[simp] theorem jac_y (P : Plane K) : jac P (y K) = pderiv 0 P := by
  simp [jac, y]

@[simp] theorem jac_C_left (a : K) (P : Plane K) : jac (C a) P = 0 := by
  simp [jac]

@[simp] theorem jac_C_right (P : Plane K) (a : K) : jac P (C a) = 0 := by
  simp [jac]

theorem jac_add_left (P Q R : Plane K) : jac (P + Q) R = jac P R + jac Q R := by
  simp only [jac, map_add]
  ring

theorem jac_add_right (P Q R : Plane K) : jac P (Q + R) = jac P Q + jac P R := by
  simp only [jac, map_add]
  ring

theorem jac_sub_right (P Q R : Plane K) : jac P (Q - R) = jac P Q - jac P R := by
  simp only [jac, map_sub]
  ring

theorem jac_sub_left (P Q R : Plane K) : jac (P - Q) R = jac P R - jac Q R := by
  simp only [jac, map_sub]
  ring

theorem jac_mul_left (P Q R : Plane K) : jac (P * Q) R = P * jac Q R + Q * jac P R := by
  simp only [jac, pderiv_mul]
  ring

theorem jac_mul_right (P Q R : Plane K) : jac P (Q * R) = Q * jac P R + R * jac P Q := by
  simp only [jac, pderiv_mul]
  ring

theorem jac_pow_left (P Q : Plane K) (n : ℕ) :
    jac (P ^ n) Q = n * P ^ (n - 1) * jac P Q := by
  simp only [jac, pderiv_pow]
  ring

theorem jac_pow_right (P Q : Plane K) (n : ℕ) :
    jac P (Q ^ n) = n * Q ^ (n - 1) * jac P Q := by
  simp only [jac, pderiv_pow]
  ring

theorem jac_C_mul_left (a : K) (P Q : Plane K) : jac (C a * P) Q = C a * jac P Q := by
  simp [jac_mul_left]

theorem jac_C_mul_right (a : K) (P Q : Plane K) : jac P (C a * Q) = C a * jac P Q := by
  simp [jac_mul_right]

theorem pderiv_subst (P Q F : Plane K) (i : Fin 2) :
    pderiv i (subst P Q F) =
      subst P Q (pderiv 0 F) * pderiv i P + subst P Q (pderiv 1 F) * pderiv i Q := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG =>
    simp only [map_add, hF, hG]
    ring
  | mul_X F j hF =>
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simp [hF, show subst P Q (X 0) = P from subst_x P Q]
      ring
    · simp [hF, show subst P Q (X 1) = Q from subst_y P Q]
      ring

/-- The factor is the Jacobian of the actual substitution, even when it is nonconstant. -/
theorem jac_subst (P Q U V : Plane K) :
    jac (subst P Q U) (subst P Q V) = subst P Q (jac U V) * jac P Q := by
  simp only [jac, pderiv_subst, map_sub, map_mul]
  ring

theorem jac_subst_right (P Q U : Plane K) :
    jac P (subst P Q U) = subst P Q (pderiv 1 U) * jac P Q := by
  simpa only [subst_x, jac_x] using jac_subst P Q (x K) U

theorem jac_subst_left (P Q U : Plane K) :
    jac (subst P Q U) Q = subst P Q (pderiv 0 U) * jac P Q := by
  simpa only [subst_y, jac_y] using jac_subst P Q U (y K)

variable {P Q U V : Plane K}

theorem IsAuto.subst_iff (h : IsAuto P Q) (U V : Plane K) :
    IsAuto (subst P Q U) (subst P Q V) ↔ IsAuto U V := by
  unfold IsAuto
  rw [← subst_comp]
  exact Bijective.of_comp_iff' (show Bijective (subst P Q) from h) (subst U V)

theorem IsAuto.target_iff (h : IsAuto U V) (P Q : Plane K) :
    IsAuto (subst P Q U) (subst P Q V) ↔ IsAuto P Q := by
  unfold IsAuto
  rw [← subst_comp]
  exact Bijective.of_comp_iff (subst P Q) h

theorem auto_swap : IsAuto (y K) (x K) :=
  (isAuto_iff_inverse _ _).2 ⟨y K, x K, by simp⟩

theorem isAuto_swap (P Q : Plane K) : IsAuto Q P ↔ IsAuto P Q := by
  simpa only [subst_x, subst_y] using auto_swap.target_iff P Q

theorem Keller.swap (h : Keller P Q) : Keller Q P := by
  obtain ⟨c, hc, hj⟩ := h
  exact ⟨-c, neg_ne_zero.mpr hc, by rw [jac_swap, hj, map_neg]⟩

theorem Keller.comp [IsDomain K] (h : Keller P Q) (k : Keller U V) :
    Keller (subst P Q U) (subst P Q V) := by
  obtain ⟨c, hc, hj⟩ := h
  obtain ⟨d, hd, h'⟩ := k
  exact ⟨d*c, mul_ne_zero hd hc, by rw [jac_subst, hj, h', subst_C, map_mul]⟩

theorem Keller.jac_ne (h : Keller P Q) : jac P Q ≠ 0 := by
  obtain ⟨c, hc, hj⟩ := h
  rw [hj]
  exact (map_ne_zero_iff C (C_injective _ _)).mpr hc

theorem Keller.pos_left (h : Keller P Q) : 0 < P.totalDegree := by
  by_contra! hz
  exact h.jac_ne ((congrArg (jac · Q)
    (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz))).trans (jac_C_left _ Q))

theorem Keller.pos_right (h : Keller P Q) : 0 < Q.totalDegree := h.swap.pos_left

end J2
