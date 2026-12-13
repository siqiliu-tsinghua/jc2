module

public import J2.Transfer.Mixed

/-! # Applications to the original common degree and horizontal row -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
  {g r s M B u v D c k n b : ℕ} {z : K} {w : Weight}

theorem EdgeData.ordinary (h : EdgeData g M B u v D c k) :
    After (mixed u v) ordinary := by
  constructor
  · simp only [mixed_zero,mixed_one,J2.ordinary,mul_one]
    have := h.pos; omega

theorem EdgeData.horizontal (h : EdgeData g M B u v D c k) :
    After (mixed u v) (axis 1) := by
  constructor
  · simp [axis,h.pos]

theorem cancel_step (hr : 0 < r)
    (h : (↑(r*D:ℕ):ℤ) ∣ (c:ℤ)*↑(r*n:ℕ)) : D ∣ c*n := by
  rw [← Nat.cast_mul] at h
  have hn : r*D ∣ c*(r*n) := by exact_mod_cast h
  rw [mul_left_comm c] at hn
  exact Nat.dvd_of_mul_dvd_mul_left hr hn

theorem Branch.step (h : Branch P Q H z g r s M B u v D c k)
    (hw : After (mixed u v) w) (ht : Top w P (↑(r*n : ℕ))) : D ∣ c*n := by
  have hh := h.transfer.weight h.minimal.keller hw ht
  rw [h.edge.cast_sum] at hh
  exact cancel_step h.degrees.left_pos hh

theorem Branch.step_gcd (h : Branch P Q H z g r s M B u v D c k) : D ∣ c*g := by
  have ht := top_ordinary (nonzero_of_jac_ne h.minimal.keller.swap.jac_ne)
  rw [h.degrees.left] at ht
  exact h.step h.edge.ordinary ht

theorem Branch.step_horizontal (h : Branch P Q H z g r s M B u v D c k)
    (ht : Top (axis 1) P (↑(r*b : ℕ))) : D ∣ c*b :=
  h.step h.edge.horizontal ht

theorem Branch.step_root (h : Branch P Q H z g r s M B u v D c k)
    (ht : Top (axis 1) P (↑(r*b : ℕ))) {p : K} (hp : p ≠ 0)
    (he : stripe P (r*b) = C p*T^r) (hn : row T ≠ 0) (t : K) :
    D ∣ c*(row T).rootMultiplicity t := by
  have hh := h.transfer.dvd h.minimal.keller h.edge.horizontal ht
    (μ := fun F => ((row F).rootMultiplicity t:ℤ)) (scales_root t)
  rw [h.edge.cast_sum] at hh
  change (↑(r*D:ℕ):ℤ) ∣ c*↑((row (stripe P (r*b))).rootMultiplicity t) at hh
  rw [he,map_mul,map_pow,row_C,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hp) (pow_ne_zero _ hn)),
    Polynomial.rootMultiplicity_C,zero_add,order_pow hn] at hh
  exact cancel_step h.degrees.left_pos hh

end J2
