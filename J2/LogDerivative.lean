module

public import J2.Factors

/-!
# Polynomial logarithmic derivatives

If the same multiplier clears both logarithmic derivatives of a nonzero
polynomial, a power of that multiplier is divisible by the polynomial.
We prove this by differentiating divisibilities, without choosing roots.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

variable {K : Type*} [Field K] [CharZero K] {A F N : Plane K}

/-- The principal ideal (A) is stable under the scaled partials. -/
def ClearsLog (A N : Plane K) : Prop := ∀ i : Fin 2, A ∣ N * pderiv i A

omit [CharZero K] in
theorem ClearsLog.map_dvd (h : ClearsLog A N) (hf : A ∣ F) (i : Fin 2) :
    A ∣ N * pderiv i F := by
  obtain ⟨R, rfl⟩ := hf
  rw [pderiv_mul, mul_add, ← mul_assoc, mul_left_comm N A]
  exact dvd_add (dvd_mul_of_dvd_left (h i) _) (dvd_mul_right A _)

omit [CharZero K] in
theorem ClearsLog.step (h : ClearsLog A N) {n : ℕ} (hf : A ∣ N ^ n * F) (i : Fin 2) :
    A ∣ N ^ (n + 1) * pderiv i F := by
  have he := h.map_dvd hf i
  have ha : N * pderiv i (N ^ n * F) =
      N ^ n * F * (n * pderiv i N) + N ^ (n + 1) * pderiv i F := by
    rw [pderiv_mul]
    cases n with
    | zero => simp
    | succ n =>
      rw [pderiv_pow, Nat.succ_sub_one, pow_succ N (n+1), pow_succ N n]
      ring
  rw [ha] at he
  exact (dvd_add_right (dvd_mul_of_dvd_left hf _)).mp he

/-- A nonzero polynomial has a nonvanishing iterated derivative of order at
most its total degree which is a constant. -/
theorem ClearsLog.descend (h : ClearsLog A N) (hn : F ≠ 0) (n : ℕ)
    (hf : A ∣ N ^ n * F) : A ∣ N ^ (n + F.totalDegree) := by
  induction hkdeg : F.totalDegree using Nat.strong_induction_on generalizing n F with
  | h k ih =>
    by_cases hz : ∀ i : Fin 2, pderiv i F = 0
    · have he := eq_C_of_pderiv_zero (hz 0) (hz 1)
      have hc : F.coeff 0 ≠ 0 := fun h0 => hn (by rw [he, h0, map_zero])
      have hu : IsUnit F := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C : K →+* Plane K)
      exact dvd_trans (hu.dvd_mul_right.mp hf) (pow_dvd_pow _ (by omega))
    · push Not at hz
      obtain ⟨i, hi⟩ := hz
      have hd := degree_pderiv_lt hi
      have hk : (pderiv i F).totalDegree < k := hd.trans_eq hkdeg
      exact (ih _ hk hi (n+1) (h.step hf i) rfl).trans (pow_dvd_pow N (by omega))

theorem ClearsLog.dvd_pow (h : ClearsLog A N) (ha : A ≠ 0) : A ∣ N ^ A.totalDegree := by
  simpa using h.descend ha 0 (by simp)

omit [CharZero K] in
theorem scaled_diff_pow (A : Plane K) (i : Fin 2) (n : ℕ) :
    A * pderiv i (A ^ n) = (n : Plane K) * A ^ n * pderiv i A := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pderiv_pow, Nat.succ_sub_one, pow_succ A n]
    ring

omit [CharZero K] in
/-- Clear the two log derivatives of a product of powers simultaneously. -/
theorem clearsLog_product {D : Plane K} (ha : A ≠ 0) (hd : D ≠ 0) (r s : ℕ)
    (h : ∀ i : Fin 2, A * D ∣
      N * ((s : Plane K) * A * pderiv i D + (r : Plane K) * D * pderiv i A)) :
    ClearsLog (A ^ r * D ^ s) N := by
  intro i
  obtain ⟨R, hR⟩ := h i
  refine ⟨R, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ha hd)
  calc
    _ = N * (D * (A * pderiv i (A^r)) * D^s + A * A^r * (D * pderiv i (D^s))) := by
      rw [pderiv_mul]
      ring
    _ = (A^r * D^s) * (N * ((s : Plane K) * A * pderiv i D +
        (r : Plane K) * D * pderiv i A)) := by
      rw [scaled_diff_pow, scaled_diff_pow]
      ring
    _ = _ := by rw [hR]; ring

end J2
