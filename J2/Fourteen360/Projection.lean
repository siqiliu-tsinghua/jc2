module

public import J2.Fourteen360.Support
public import J2.Transfer.Swap

/-! # Quadratic inversion and the sextic and decic polynomials -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

structure Inverted (n : ℕ) (P : Plane K) (δ : K) (A : Plane K) : Prop where
  box : TwoTen.Ten.Box P (8*n) (2*n) δ
  pull : Pull (8*n) δ P A

theorem inverted (h : TwoTen.Ten.Box P (8*n) (2*n) δ) : ∃ A, Inverted n P δ A := by
  obtain ⟨A,ha⟩ := Five357.pull h
  exact ⟨A,h,ha⟩

/-- The first variable of this polynomial represents the quadratic parameter.
The degree in the second variable is at most twice the primitive numerator. -/
def output (n : ℕ) (A : Plane K) := reindex (dir 1 1) (↑(9*n:ℕ)) 1 A

/-- Reciprocal in the second variable, for reading the terminal edge. -/
def reciprocal (n : ℕ) (M : Plane K) := reindex (dir 0 1) (↑(2*n:ℕ)) 0 M

namespace Inverted

variable (h : Inverted n P δ A)
include h

theorem heavy : Bound (inward 1 2) P (-↑(14*n:ℕ)) := by
  rw [show 14*n = 2*(8*n)-2*n by omega]
  exact h.box.inner

theorem degree : Bound (dir 1 1) A (↑(9*n:ℕ)) := by
  have hm : Bound (dir 1 0) (invert 1 (2*(8*n)) P) (↑(9*n:ℕ)) := by
    intro d hd
    obtain ⟨m,he,rfl⟩ := reindex_hit hd
    have hl := h.heavy _ he
    rw [wt_inward] at hl
    rw [wt_dir,idx_left,idx_right,wt_dir]
    norm_num
    omega
  exact (h.pull.transfer (a := 1) (b := 0) (by decide) hm).mono (by omega)

theorem height : Bound (dir 0 1) A (↑(2*n:ℕ)) := by
  have hm : Bound (dir 2 1) (invert 1 (2*(8*n)) P) (↑(18*n:ℕ)) := by
    intro d hd
    obtain ⟨m,he,rfl⟩ := reindex_hit hd
    have hl := h.heavy _ he
    have ht := h.box.degree _ he
    rw [wt_inward] at hl
    rw [wt_dir] at ht
    rw [wt_dir,idx_left,idx_right,wt_dir]
    norm_num
    omega
  exact (h.pull.transfer (a := 0) (b := 1) (by decide) hm).mono (by omega)

theorem total : Bound (dir 1 1) (output n A) (↑(9*n:ℕ)) := by
  intro d hd
  obtain ⟨m,he,rfl⟩ := reindex_hit hd
  have ht := h.degree _ he
  rw [wt_dir] at ht
  rw [wt_dir,idx_left,idx_right,wt_dir]
  omega

theorem vertical : Bound (dir 0 1) (output n A) (↑(2*n:ℕ)) := by
  intro d hd
  obtain ⟨m,he,rfl⟩ := reindex_hit hd
  have ht := h.height _ he
  simpa only [wt_dir,idx_right,mul_zero] using ht

end Inverted

end J2.Fourteen360
