module

public import J2.Degree

/-! # Triangular inversion and reduction by a linear coordinate -/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

section
variable {K : Type*} [CommRing K] {P Q : Plane K}

/-- Elementary target shear. The inverse adds back exactly the same power. -/
theorem auto_shear (c : K) (n : ℕ) :
    IsAuto (x K) (y K - C c * x K ^ n) := by
  rw [isAuto_iff_inverse]
  exact ⟨x K, y K + C c * x K ^ n, by simp⟩

theorem isAuto_shear_iff (P Q : Plane K) (c : K) (n : ℕ) :
    IsAuto P (Q - C c * P ^ n) ↔ IsAuto P Q := by
  simpa using (auto_shear c n).target_iff P Q

theorem Keller.shear (h : Keller P Q) (c : K) (n : ℕ) :
    Keller P (Q - C c * P ^ n) := by
  obtain ⟨a, ha, hj⟩ := h
  exact ⟨a, ha, by simp [jac_sub_right, jac_C_mul_right, jac_pow_right, hj]⟩

end

variable {K : Type*} [Field K] [CharZero K] {P Q R : Plane K}

theorem auto_triangular {a : K} (ha : a ≠ 0) (h : pderiv 1 Q = C a) :
    IsAuto (x K) Q := by
  let H := Q - C a * y K
  have hz : pderiv 1 H = 0 := by simp [H, h, y]
  have h1 : C a⁻¹ * C a = (1 : Plane K) := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have h2 : C a * C a⁻¹ = (1 : Plane K) := (mul_comm _ _).trans h1
  rw [isAuto_iff_inverse]
  refine ⟨x K, C a⁻¹ * (y K - H), subst_x _ _, ?_, subst_x _ _, ?_⟩
  · rw [map_mul, subst_C, map_sub, subst_y, subst_of_pderiv_one_zero hz]
    dsimp [H]
    rw [sub_sub_cancel, ← mul_assoc, h1, one_mul]
  · have eq : Q = H + C a * y K := (sub_add_cancel Q _).symm
    rw [eq, map_add, subst_of_pderiv_one_zero hz, map_mul, subst_C, subst_y,
      ← mul_assoc, h2, one_mul, add_sub_cancel]

theorem auto_triangular' {a : K} (ha : a ≠ 0) (h : pderiv 0 P = C a) :
    IsAuto P (y K) := by
  have hd : pderiv 1 (subst (y K) (x K) P) = C a := by
    rw [pderiv_subst, h]
    simp [x, y]
  have k := (auto_swap.subst_iff P (y K)).mp
  apply k
  rw [subst_y, isAuto_swap]
  exact auto_triangular ha hd

/-- A Keller pair with a known first coordinate is invertible. -/
theorem Keller.of_coordinate (h : Keller P Q) (hr : Keller P R) (hR : IsAuto P R) :
    IsAuto P Q := by
  obtain ⟨F, rfl⟩ := (show Function.Surjective (subst P R) from hR.2) Q
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, hd⟩ := hr
  rw [jac_subst_right, hd] at he
  have h₁ : pderiv 1 F = C (a * b⁻¹) := by
    apply hR.1
    rw [subst_C, map_mul, ← he, mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, mul_one]
  simpa using hR.comp (auto_triangular (mul_ne_zero ha (inv_ne_zero hb)) h₁)

/-- It is enough for either derivative of the first component to be a nonzero constant. -/
theorem Keller.of_constant_partial (h : Keller P Q) (i : Fin 2) {a : K}
    (ha : a ≠ 0) (hd : pderiv i P = C a) : IsAuto P Q := by
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact h.of_coordinate ⟨a, ha, (jac_y _).trans hd⟩ (auto_triangular' ha hd)
  · have hc : Keller (x K) P := ⟨a, ha, (jac_x _).trans hd⟩
    exact h.of_coordinate hc.swap ((isAuto_swap _ _).mpr (auto_triangular ha hd))

theorem Keller.of_linear_left (h : Keller P Q) (hp : P.totalDegree ≤ 1) : IsAuto P Q := by
  have nz : ∃ i, pderiv i P ≠ 0 := by
    by_contra! hz
    exact h.jac_ne (by rw [eq_C_of_pderiv_zero (hz 0) (hz 1), jac_C_left])
  obtain ⟨i, hi⟩ := nz
  have hd : (pderiv i P).totalDegree = 0 := by
    have := degree_pderiv_le P i
    omega
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  exact h.of_constant_partial i (fun hz => hi (by rw [he, hz, map_zero])) he

theorem Keller.of_linear_right (h : Keller P Q) (hq : Q.totalDegree ≤ 1) : IsAuto P Q :=
  (isAuto_swap _ _).mp (h.swap.of_linear_left hq)

theorem jc2_le_1 (K : Type*) [Field K] [CharZero K] : JC₂ 1 K :=
  fun _ _ hd h => h.of_linear_left ((le_max_left _ _).trans hd)

end J2
