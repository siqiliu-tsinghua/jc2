module

public import J2.Fourteen360.Edge

/-! # Translation of the reciprocal edge to the origin -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def shift (b : K) := subst (x K+C b) (y K)
def src (b δ : K) (M : Plane K) := center (δ/2) (shift b M)

theorem axis1 : axis 1 = dir 0 1 := by funext j; fin_cases j <;> rfl
theorem axis0 : axis 0 = dir 1 0 := by funext j; fin_cases j <;> rfl

private theorem shifted {w : Weight} {r : ℤ} (h : Bound w M r)
    (hx : 0 ≤ w 0) (b : K) : Bound w (shift b M) r :=
  h.subst ((bound_x K _).add ((bound_C _ _).mono hx)) (bound_y K _)

private theorem reciprocal_shift (h : Bound (dir 0 1) M (↑(2*n:ℕ))) (b : K) :
    reciprocal n (shift b M) = center b (reciprocal n M) := by
  have hx := (bound_x K (dir 0 1)).add ((bound_C _ b).mono (by decide))
  have hy := bound_y K (dir 0 1)
  have ht : reindex (dir 0 1) (dir 0 1 0) 0 (x K+C b) = y K+C b := by
    rw [map_add,reindex_C]
    simpa [wt_dir,monomial_pair] using
      congrArg (· + C b) (reindex_term (dir 0 1) 0 0 (idx 1 0) (1:K))
  have hu : reindex (dir 0 1) (dir 0 1 1) 0 (y K) = 1 := by
    simpa [wt_dir,monomial_pair] using reindex_term (dir 0 1) 1 0 (idx 0 1) (1:K)
  rw [reciprocal,reciprocal,shift,center,M.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [reindex_subst_term hx hy (h _ hm),ht,hu,one_pow,mul_one,reindex_term,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y]

private theorem reciprocal_entry (h : Bound (dir 0 1) M (↑(2*n:ℕ))) {i j : ℕ} (hj : j ≤ 2*n) :
    entry (reciprocal n M) (2*n-j) i = entry M i j := by
  rw [reciprocal,entry,entry]
  conv_lhs => rw [M.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [M.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,coeff_monomial,coeff_monomial,wt_dir]
  have h' : idx (↑(2*n:ℕ)-((d 0:ℤ)*0+d 1*1)).toNat (d 0) = idx (2*n-j) i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

structure Support (n : ℕ) (M : Plane K) : Prop where
  total : Bound (dir 1 1) M (↑(9*n:ℕ))
  vertical : Bound (dir 0 1) M (↑(2*n:ℕ))
  edge : Bound (dir (-1) 5) M (↑(3*n:ℕ))
  corner : entry M (7*n) (2*n) ≠ 0

private theorem supported (ht : Bound (dir 1 1) M (↑(9*n:ℕ)))
    (hv : Bound (dir 0 1) M (↑(2*n:ℕ))) (hn : border (reciprocal n M) ≠ 0)
    (he : Bound (inward 1 5) (reciprocal n M) (-↑(7*n:ℕ))) :
    Support n M := by
  have hf : Bound (dir (-1) 5) M (↑(3*n:ℕ)) := by
    intro m hm
    have hh := hv _ hm
    rw [wt_dir] at hh
    have hh' : idx (2*n-m 1) (m 0) ∈ (reciprocal n M).support := by
      rw [mem_support_iff,← entry,reciprocal_entry hv (by omega),entry,idx_eta]
      exact mem_support_iff.mp hm
    have h₀ := he _ hh'
    rw [wt_inward,idx_left,idx_right] at h₀
    rw [wt_dir]
    omega
  refine ⟨ht,hv,hf,?_⟩
  obtain ⟨m,hm,hj⟩ := reindex_hit (show idx 0 (border (reciprocal n M)).natDegree ∈
    (reciprocal n M).support by
      rw [mem_support_iff,← border_coeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hn)
  have h₁ := ht _ hm
  have h₂ := hv _ hm
  have h₃ := hf _ hm
  rw [wt_dir] at h₁ h₂ h₃
  rw [idx_eq_iff,wt_dir] at hj
  have : m = idx (7*n) (2*n) := exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
  exact mem_support_iff.mp (this ▸ hm)

theorem Inverted.support [CharZero K] (h : Inverted n P δ A) (hc : c ≠ 0)
    (he : Starts (center c (focus 1 2 (14*n) P)) (7*n))
    (ht : Bound (inward 1 5) (center c (focus 1 2 (14*n) P)) (-↑(7*n:ℕ))) :
    Support n (src (c^2) δ (output n A)) := by
  have he' := h.edge hc he ht
  dsimp only at he'
  rw [← reciprocal_shift h.vertical] at he'
  have hs := supported (shifted h.total (by decide) (c^2))
    (shifted h.vertical (by decide) _) he'.1 he'.2
  refine ⟨hs.total.subst (bound_x _ _) (bound_center (by decide) _),
    hs.vertical.subst (bound_x _ _) (bound_center (by decide) _),
    hs.edge.subst (bound_x _ _) (bound_center (by decide) _),?_⟩
  unfold src
  rw [← slice_coeff,shift_slice (by rw [axis1]; exact hs.vertical),slice_coeff]
  exact hs.corner

end J2.Fourteen360
