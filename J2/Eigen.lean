module

public import J2.Substitution

/-!
# Reducing an auxiliary polynomial by shears

A nonzero eigenvector for the bracket with L implies a lower bound
on every weight of L, even if that weight of the eigenvector is negative.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
variable {K : Type*} [Field K] {P Q U V : Plane K} {w : Weight} {a : ℤ}

def Eigen (Q : Plane K) : Prop := ∃ P : Plane K, P ≠ 0 ∧ jac P Q = P

theorem Eigen.lower (h : Eigen Q) (hq : Bound w Q a) : w 0 + w 1 ≤ a := by
  obtain ⟨P,hp,hj⟩ := h
  obtain ⟨b,hb⟩ := top_exists w hp
  have hh := hb.bound.jac hq
  rw [hj] at hh
  have := hb.le hh
  omega

theorem Eigen.subst (h : Eigen Q) (hj : jac U V = 1) (ha : IsAuto U V) :
    Eigen (J2.subst U V Q) := by
  obtain ⟨P,hp,he⟩ := h
  exact ⟨_,(map_ne_zero_iff (J2.subst U V) ha.1).mpr hp,
    by rw [jac_subst, hj, he, mul_one]⟩

theorem Eigen.ne_x_only (h : Eigen Q) (hq : Bound (dir 0 1) Q 0) : False := by
  have := h.lower hq
  simp at this

theorem Eigen.ne_y_only (h : Eigen Q) (hq : Bound (dir 1 0) Q 0) : False := by
  have := h.lower hq
  simp at this

theorem eigen_xy_xpow {b c : K} (n : ℕ)
    (h : Eigen (C b * (x K * y K) + C c * x K ^ (n + 1))) :
    b ≠ 0 := by
  intro he
  rw [he, map_zero, zero_mul, zero_add] at h
  apply h.ne_x_only
  simpa using ((bound_x K (dir 0 1)).pow (n+1)).C_mul c

theorem shear_xy_xpow {b : K} (c : K) (n : ℕ) (hb : b ≠ 0) :
    subst (x K) (y K - C (c/b) * x K^n)
      (C b * (x K * y K) + C c * x K^(n+1)) = C b * (x K * y K) := by
  have he : C b * C (c/b) = (C c : Plane K) := by rw [← map_mul, mul_div_cancel₀ c hb]
  simp only [map_add, map_mul, subst_C, subst_x, subst_y, map_pow]
  rw [pow_succ]
  calc
    _ = C b * (x K * y K) + (C c - C b * C (c/b)) * x K ^ n * x K := by ring
    _ = _ := by rw [he, sub_self, zero_mul, zero_mul, add_zero]

theorem jac_shear (c : K) (n : ℕ) :
    jac (x K) (y K - C c * x K ^ n) = 1 := by simp [jac_sub_right, jac_pow_right,
      jac_C_mul_right, x, y]

theorem keller_of_jac_one (h : jac P Q = 1) : Keller P Q := ⟨1,one_ne_zero,by rw [h,map_one]⟩

theorem isHom_shear {n : ℕ} (c : K) (h : (n : ℤ) * w 0 = w 1) :
    IsWeightedHomogeneous w (y K - C c * x K ^ n) (w 1) := by
  have hh := (isWeightedHomogeneous_X K w 0).pow n
  rw [nsmul_eq_mul,h] at hh
  exact (isWeightedHomogeneous_X K w 1).sub (hh.C_mul c)

/-- Homogeneous linear changes with determinant one. -/
structure LinearChange (U V : Plane K) : Prop where
  left : IsWeightedHomogeneous ordinary U 1
  right : IsWeightedHomogeneous ordinary V 1
  det : jac U V = 1

theorem LinearChange.keller (h : LinearChange U V) : Keller U V := keller_of_jac_one h.det

theorem LinearChange.auto [CharZero K] (h : LinearChange U V) : IsAuto U V :=
  h.keller.of_linear_left (Bound.totalDegree_le (d := 1) (bound_of_homogeneous h.left))

theorem LinearChange.comp (h : LinearChange U V) (g : LinearChange P Q) :
    LinearChange (subst U V P) (subst U V Q) :=
  ⟨homogeneous_subst g.left h.left h.right, homogeneous_subst g.right h.left h.right,
    by rw [jac_subst, h.det, g.det, map_one, mul_one]⟩

theorem linear_shear (c : K) : LinearChange (x K) (y K - C c * x K) := by
  have h : LinearChange (x K) (y K - C c * x K ^ 1) :=
    ⟨isWeightedHomogeneous_X K ordinary 0, isHom_shear (w := ordinary) c (by simp [ordinary]),
      jac_shear _ _⟩
  simpa using h

theorem linear_shear_x (c : K) : LinearChange (x K - C c * y K) (y K) :=
  ⟨(isWeightedHomogeneous_X K ordinary 0).sub ((isWeightedHomogeneous_X K ordinary 1).C_mul c),
    isWeightedHomogeneous_X K ordinary 1, by simp [x]⟩

theorem eigen_xy_y2 {b c : K} (h : Eigen (C b * (x K * y K) + C c * y K ^ 2)) :
    b ≠ 0 := by
  intro he
  rw [he, map_zero, zero_mul, zero_add] at h
  apply h.ne_y_only
  simpa using ((bound_y K (dir 1 0)).pow 2).C_mul c

theorem shear_xy_y2 {b : K} (c : K) (hb : b ≠ 0) :
    subst (x K - C (c/b) * y K) (y K)
      (C b * (x K * y K) + C c * y K^2) = C b * (x K * y K) := by
  have he : C b * C (c/b) = (C c : Plane K) := by rw [← map_mul, mul_div_cancel₀ c hb]
  simp only [map_add, map_mul, subst_C, subst_x, subst_y, map_pow]
  calc
    _ = C b * (x K * y K) + (C c - C b * C (c/b)) * y K ^ 2 := by ring
    _ = _ := by rw [he, sub_self, zero_mul, add_zero]

end J2
