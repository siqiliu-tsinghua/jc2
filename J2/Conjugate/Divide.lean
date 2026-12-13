module

public import J2.Conjugate.Chart

/-! # Exact division and the upper degree in the second variable -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Conjugate
open Eleven Residue TwoRoots QuadraticChart

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K}

theorem slice_pad (P : Plane K) (n i : ℕ) :
    slice (y K^n*P) (i+n) = slice P i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,Nat.add_succ,slice_y_mul,ih]

structure Chart (c : K) (H P W : Plane K) : Prop where
  clear : numerator c H = y K^33*W
  turn : den c^18*W = series c P
  bound : Bound (axis 1) W (↑(3:ℕ))

theorem chart {H : Plane K} (hH : Bound ordinary H 18)
    (h : Bound (dir 2 1) P 36) (hl : Bound (inward 1 4) P (-33))
    (he : P = subst (delta c) (y K) H) :
    ∃ W : Plane K, Chart c H P W := by
  have hh := chart_eq c hH h hl he
  have hc : IsCoprime (y K^33) (den c^18) := by
    apply IsCoprime.pow
    exact ⟨C c*x K*y K,1,by rw [den]; ring⟩
  obtain ⟨W,hW⟩ := hc.dvd_of_dvd_mul_left (show y K^33 ∣ den c^18*numerator c H
    by rw [hh]; exact dvd_mul_right _ _)
  refine ⟨W,hW,?_,?_⟩
  · rw [hW,mul_left_comm] at hh
    exact mul_left_cancel₀ (pow_ne_zero 33 (X_ne_zero _)) hh
  apply horizontal_bound
  intro i hi
  rw [← slice_pad W 33,← hW]
  exact (numerator_bound c hH).slice_zero (by omega)

end J2.Conjugate
