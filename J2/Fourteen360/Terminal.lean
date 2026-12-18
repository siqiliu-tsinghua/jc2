module

public import J2.Fourteen360.Shift

/-! # Support after clearing the final denominator -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def terminal (n : ℕ) (M : Plane K) := reindex (dir (-1) 5) (↑(3*n:ℕ)) 1 M

private theorem terminal_entry (h : Support n M) {i j m : ℕ} (he : m+5*j = 3*n+i) :
    entry (terminal n M) m j = entry M i j := by
  rw [terminal,entry,entry]
  conv_lhs => rw [M.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [M.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h.edge d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx (↑(3*n:ℕ)-((d 0:ℤ)*(-1)+d 1*5)).toNat (d 1) = idx m j ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by rw [idx_left]; omega) (by simp)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

theorem Support.slice (h : Support n M) {j t : ℕ} (he : 5*j = t+3*n) :
    J2.slice M j = Polynomial.X^t * J2.slice (terminal n M) j := by
  ext i
  rw [slice_coeff,Polynomial.coeff_X_pow_mul']
  split_ifs with hm
  · rw [slice_coeff,terminal_entry h (i := i) (by omega)]
  by_contra hn
  have h₁ := h.edge _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at h₁
  omega

structure Terminal (n : ℕ) (P : Plane K) : Prop where
  upper : Bound (dir 1 6) P (↑(12*n:ℕ))
  lower : Bound (inward 5 1) P (-↑(3*n:ℕ))
  nz : entry P 0 (2*n) ≠ 0

theorem Support.terminal (h : Support n M) : Terminal n (Fourteen360.terminal n M) := by
  refine ⟨?_,?_,(terminal_entry h (by omega : 0+5*(2*n) = 3*n+7*n)).trans_ne h.corner⟩
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    have h₁ := h.total _ hm
    have h₂ := h.edge _ hm
    rw [wt_dir] at h₁ h₂
    rw [wt_dir,idx_left,idx_right,wt_dir]
    omega
  · intro d hd
    obtain ⟨m,hm,rfl⟩ := reindex_hit hd
    rw [wt_inward,idx_left,idx_right,wt_dir]
    omega

theorem Terminal.vertical (h : Terminal n P) : Bound (axis 1) P (↑(2*n:ℕ)) := by
  intro d hd
  have hh := h.upper _ hd
  rw [wt_dir] at hh
  rw [wt_axis]
  omega

theorem Terminal.top (h : Terminal n P) : slice P (2*n) = Polynomial.C (entry P 0 (2*n)) := by
  ext i
  rw [slice_coeff,Polynomial.coeff_C]
  split_ifs with hi
  · rw [hi]
  by_contra hn
  have hh := h.upper _ (mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hh
  omega

end J2.Fourteen360
