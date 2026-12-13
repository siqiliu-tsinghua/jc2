module

public import J2.Weight
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Commuting weighted homogeneous forms

Euler's identity is used for arbitrary integer weights. A rational function
whose two formal derivatives vanish is treated by reducing its numerator and
denominator in the polynomial UFD.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2
variable {K : Type*} {w : Weight} {a b : ℤ}

/-- Signed Euler identity, also for a mixed face. -/
theorem euler [CommRing K] {P : Plane K} (h : IsWeightedHomogeneous w P a) :
    (w 0 : Plane K) * (x K * pderiv 0 P) +
      (w 1 : Plane K) * (y K * pderiv 1 P) = (a : Plane K) * P := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ihp ihq =>
    simp only [map_add, mul_add]
    rw [← ihp, ← ihq]
    ring
  | monomial m c hm =>
    change wt w m = a at hm
    rw [← hm, wt_pair, x, y, X_mul_pderiv_monomial, X_mul_pderiv_monomial,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

variable [Field K] [CharZero K] {P Q : Plane K}

theorem proportional_of_cross (hp : P ≠ 0) (hq : Q ≠ 0)
    (h : ∀ i : Fin 2, P * pderiv i Q = Q * pderiv i P) :
    ∃ c : K, c ≠ 0 ∧ Q = C c * P := by
  obtain ⟨A, B, D, hr, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors P hp Q
  have hd := left_ne_zero_of_mul hp
  have h' (i : Fin 2) : A * pderiv i B = B * pderiv i A := by
    have hi := h i
    rw [pderiv_mul, pderiv_mul] at hi
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    calc
      _ = D * A * (pderiv i D * B + D * pderiv i B) -
          D * A * (pderiv i D * B) := by ring
      _ = _ := by rw [hi]; ring
  have ha (i : Fin 2) : pderiv i A = 0 :=
    pderiv_eq_zero_of_dvd (hr.dvd_of_dvd_mul_left ((h' i) ▸ dvd_mul_right A (pderiv i B)))
  have hb (i : Fin 2) : pderiv i B = 0 :=
    pderiv_eq_zero_of_dvd (hr.symm.dvd_of_dvd_mul_left ((h' i).symm ▸ dvd_mul_right B (pderiv i A)))
  have ea := eq_C_of_pderiv_zero (ha 0) (ha 1)
  have eb := eq_C_of_pderiv_zero (hb 0) (hb 1)
  have na : A.coeff 0 ≠ 0 := fun hz =>
    right_ne_zero_of_mul hp (by rw [ea, hz, map_zero])
  have nb : B.coeff 0 ≠ 0 := fun hz =>
    right_ne_zero_of_mul hq (by rw [eb, hz, map_zero])
  refine ⟨B.coeff 0 / A.coeff 0, div_ne_zero nb na, ?_⟩
  calc
    _ = D * C (B.coeff 0) := congrArg (D * ·) eb
    _ = D * (C (B.coeff 0 / A.coeff 0) * C (A.coeff 0)) := by
      rw [← map_mul, div_mul_cancel₀ _ na]
    _ = _ := by rw [← ea]; ring

omit [CharZero K] in
theorem cross_of_jac_zero (hp : IsWeightedHomogeneous w P a)
    (hq : IsWeightedHomogeneous w Q b) (hj : jac P Q = 0) (i : Fin 2) :
    (a : Plane K) * P * pderiv i Q = (b : Plane K) * Q * pderiv i P := by
  rw [← euler hp, ← euler hq]
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl
  · calc
      _ = ((w 0 : Plane K) * (x K * pderiv 0 Q) +
            (w 1 : Plane K) * (y K * pderiv 1 Q)) * pderiv 0 P -
          (w 1 : Plane K) * y K * jac P Q := by unfold jac; ring
      _ = _ := by rw [hj, mul_zero, sub_zero]
  · calc
      _ = ((w 0 : Plane K) * (x K * pderiv 0 Q) +
            (w 1 : Plane K) * (y K * pderiv 1 Q)) * pderiv 1 P +
          (w 0 : Plane K) * x K * jac P Q := by unfold jac; ring
      _ = _ := by rw [hj, mul_zero, add_zero]

theorem proportional_of_jac_zero (hp : IsWeightedHomogeneous w P a)
    (hq : IsWeightedHomogeneous w Q a) (ha : a ≠ 0) (hn : P ≠ 0) (hm : Q ≠ 0)
    (hj : jac P Q = 0) : ∃ c : K, c ≠ 0 ∧ Q = C c * P := by
  apply proportional_of_cross hn hm
  intro i
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr ha : (a : Plane K) ≠ 0)
  rw [← mul_assoc, ← mul_assoc]
  exact cross_of_jac_zero hp hq hj i

/-- Integer powers remove the ratio of the two face weights. -/
theorem proportional_powers (hp : IsWeightedHomogeneous w P a)
    (hq : IsWeightedHomogeneous w Q b) (hn : P ≠ 0) (hm : Q ≠ 0)
    (hj : jac P Q = 0) {r s : ℕ} (he : s • a = r • b) (hne : s • a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ Q ^ r = C c * P ^ s := by
  have hh := hq.pow r
  rw [← he] at hh
  exact proportional_of_jac_zero (hp.pow s) hh hne (pow_ne_zero _ hn)
    (pow_ne_zero _ hm) (by simp [jac_pow_left, jac_pow_right, hj])

end J2
