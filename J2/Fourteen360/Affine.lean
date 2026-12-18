module

public import J2.Fourteen360.Projection

/-! # The affine quadratic substitution and its reciprocal -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def linear (δ : K) := 1-C δ*x K

theorem linear_top (δ : K) : Bound (dir 0 1) (disc δ) 2 :=
  (Five357.disc_top δ (by decide : (0:ℤ) ≤ 1)).bound

theorem linear_reverse (δ : K) :
    reindex (dir 0 1) 2 0 (disc δ) = linear δ := by
  have hy := bound_y K (dir 0 1)
  have ht : reindex (dir 0 1) 1 0 (y K) = 1 := by
    simpa [wt_dir,monomial_pair] using reindex_term (dir 0 1) 1 0 (idx 0 1) (1:K)
  change reindex (dir 0 1) (dir 0 1 1+dir 0 1 1) 0 _ = _
  rw [disc,hy.reindex_mul (hy.sub ((bound_C _ _).mono (by decide))),map_sub,reindex_C,
    dir_one,ht]
  simp [linear]

theorem flat (δ : K) : Bound (dir 1 0) (disc δ) 0 :=
  (Five357.disc_top δ (by decide : (0:ℤ) ≤ 0)).bound

theorem flat_reverse (δ : K) : reindex (dir 1 0) 0 1 (disc δ) = disc δ := by
  have hy := bound_y K (dir 1 0)
  have ht : reindex (dir 1 0) 0 1 (y K) = y K := by
    simpa using reindex_xy (dir 1 0) 0 0 1 (1:K)
  change reindex (dir 1 0) (dir 1 0 1+dir 1 0 1) 1 _ = _
  rw [disc,hy.reindex_mul (hy.sub ((bound_C _ _).mono (by decide))),map_sub,reindex_C,
    dir_one,ht]
  simp

theorem shifted_reverse (δ : K) : reindex (dir 1 0) 1 1 (x K*disc δ) = disc δ := by
  have ht : reindex (dir 1 0) 1 1 (x K) = 1 := by
    simpa using reindex_xy (dir 1 0) 1 1 0 (1:K)
  change reindex (dir 1 0) (dir 1 0 0+0) 1 _ = _
  rw [(bound_x _ _).reindex_mul (flat δ),dir_zero,ht,one_mul,flat_reverse]

theorem Inverted.through (h : Inverted n P δ A) :
    reindex (dir 1 0) (↑(9*n:ℕ)) 1 (push δ (invert 1 (2*(8*n)) P)) =
      disc δ^(8*n)*output n A := by
  have hx := bound_x K (dir 1 0)
  have hy : Bound (dir 1 0) (x K*y K) (dir 1 1 1) := (hx.mul (bound_y _ _)).mono (by decide)
  have ht : reindex (dir 1 0) (dir 1 1 0) 1 (x K) = 1 := by
    simpa using reindex_xy (dir 1 0) 1 1 0 (1:K)
  have hu : reindex (dir 1 0) (dir 1 1 1) 1 (x K*y K) = y K := by
    simpa using reindex_xy (dir 1 0) 1 1 1 (1:K)
  have hl := h.degree.subst hx hy
  rw [← h.pull,Five357.line,show (↑(9*n:ℕ):ℤ) = ↑(8*n:ℕ)*0+↑(9*n:ℕ) by ring,
    ((flat δ).pow _).reindex_mul hl,(flat δ).reindex_pow,flat_reverse,
    h.degree.reindex_subst hx hy ht,hu,subst_id]
  rfl

theorem Inverted.monomial (h : Inverted n P δ A) {m : Exponent} (hm : m ∈ P.support)
    (a : K) :
    reindex (dir 1 0) (↑(9*n:ℕ)) 1 (push δ (invert 1 (2*(8*n)) (MvPolynomial.monomial m a))) =
      C a*(x K^(m 0+m 1-7*n)*(disc δ^(16*n-(m 0+m 1))*y K^(m 1))) := by
  have h₁ := h.heavy _ hm
  have h₂ := h.box.degree _ hm
  rw [wt_inward] at h₁
  rw [wt_dir] at h₂
  have ht : reindex (dir 1 0) 0 1 (y K) = y K := by
    simpa using reindex_xy (dir 1 0) 0 0 1 (1:K)
  have h₃ : Bound (dir 1 0) (x K*disc δ) (dir 1 0 0) := ((bound_x K _).mul (flat δ)).mono (by decide)
  rw [push,invert,reindex_monomial,
    reindex_subst_term h₃ (bound_y _ _) (by simp only [wt_dir,idx_left,idx_right,Nat.cast_one]; omega),
    idx_left,idx_right,dir_zero,dir_one,shifted_reverse,ht]
  simp only [wt_dir,idx_left,idx_right,Nat.cast_one,mul_one,mul_zero,add_zero]
  rw [show (↑(2*(8*n):ℕ)-((m 0:ℤ)+m 1)).toNat = 16*n-(m 0+m 1) by omega]
  congr 4
  omega

end J2.Fourteen360
