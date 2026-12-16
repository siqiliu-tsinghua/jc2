module

public import J2.FoldPlane.Bracket

/-! # From folded coefficient tables to ordinary polynomials -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {J b z : K}
    {i j k m n r s a d : ℕ}

/-- Store a column at the power of Y and a row at the power of X. -/
def tab (P : Plane K) : Series K := fun k m => entry P m k

theorem tab_ext (h : ∀ k m, tab P k m = tab Q k m) : P = Q := by
  apply slice_ext
  intro k
  ext m
  rw [slice_coeff,slice_coeff]
  exact h k m

theorem tab_dvd (h : ∀ k m, m < n → tab P k m = 0) : x K^n ∣ P := by
  apply x_pow_dvd
  intro t ht
  by_contra! he
  have hh := h (t 1) (t 0) he
  unfold tab entry at hh
  rw [show idx (t 0) (t 1) = t from exp_ext (by simp) (by simp)] at hh
  exact mem_support_iff.mp ht hh

theorem tab_mul (P Q : Plane K) (k m : ℕ) :
    tab (P*Q) k m =
      Fold.row (tab P) (tab Q) (coeffs (fun _ _ _ _ => 1)) k m := by
  unfold tab
  rw [entry_mul,Finset.sum_comm]
  simp [Fold.row,Fold.coeffs]

theorem entry_lateral (r : ℕ) (P : Plane K) (i j : ℕ) :
    entry (lateral r P) i j = ((r:K)-j)*entry P i j := by
  rw [lateral,← map_natCast (C : K →+* Plane K),entry_sub,entry_scale,
    Check.entry_euler P i j 1,idx_right,sub_mul]

theorem tab_cross (r s : ℕ) (P Q : Plane K) (k m : ℕ) :
    tab (cross r s P Q) k m =
      Fold.row (tab P) (tab Q) (coeffs (jacWeight r s)) k m := by
  unfold tab
  rw [cross,entry_sub,entry_mul,entry_mul]
  simp only [Check.entry_radial,entry_lateral,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold Fold.coeffs jacWeight
  push_cast
  ring

def pack (r n : ℕ) (F : Series K) : Plane K :=
  ∑ k ∈ Finset.range (r+1), ∑ m ∈ Finset.range (n+1), C (F k m)*(x K^m*y K^k)

theorem tab_pack {F : Series K} (h : ∀ k m, F k m ≠ 0 → k ≤ r ∧ m ≤ n) :
    tab (pack r n F) = F := by
  funext k m
  have hv (i j : ℕ) :
      (C (F i j)*(x K^j*y K^i)).coeff (idx m k) =
        if j = m ∧ i = k then F i j else 0 := entry_monomial _ _ _ _ _
  simp only [tab,pack,entry,coeff_sum,hv]
  by_cases ht : k ≤ r ∧ m ≤ n
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
    · simp [Finset.mem_range,show m < n+1 by omega]
    intro i _ hi
    simp [hi]
  rw [not_ne_iff.mp (mt (h k m) ht)]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right]
  simp only [Finset.mem_range] at hi hj
  omega

end J2.FoldPlane
