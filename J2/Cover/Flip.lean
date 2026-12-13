module

public import J2.Cover.Probe

/-! # Reading the coordinates T and z T^k in a reversed quadratic chart -/

@[expose] public section
noncomputable section
namespace J2.Cover
open MvPolynomial TwoRoots

variable {K L : Type*} [Field K] [Field L] {P : Plane K} {k m : ℕ}

def flipDir (k : ℕ) := mixed (-1) (-(k:ℤ))

def flip (k m : ℕ) (P : Plane K) := reindex (flipDir k) m 0 P

theorem at_flip (h : Bound (flipDir k) P m) (f : K →+* L) {A : L} (ha : A ≠ 0) (B : L) :
    atPair f A B (flip k m P) = A^m * atPair f ((A^k)⁻¹*B) A P := by
  rw [flip,P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : A^((m:ℤ)-wt (flipDir k) i).toNat = A^m*(((A^k)⁻¹)^(i 0)*A^(i 1)) := by
    rw [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (h i hi)),
      ← zpow_natCast _ (i 0),← zpow_natCast _ (i 1),← zpow_natCast _ k,← zpow_neg,
      ← zpow_mul,← zpow_natCast _ m,← zpow_add₀ ha,← zpow_add₀ ha]
    congr 1
    rw [flipDir,wt_mixed]
    ring
  rw [reindex_term,monomial_pair,map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,
    map_mul,map_mul,map_pow,map_pow,at_C,at_x,at_y,mul_pow,he]
  ring

theorem entry_flip (h : Bound (flipDir k) P m) {i j n : ℕ} (he : m+j = n+k*i) :
    entry (flip k m P) n i = entry P i j := by
  rw [entry,entry,flip]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hh := h l hl
  rw [reindex_monomial,coeff_monomial,coeff_monomial]
  have ht : idx ((m:ℤ)-wt (flipDir k) l).toNat (l 0) = idx n i ↔ l = idx i j := by
    rw [idx_eq_iff]
    rw [flipDir,wt_mixed] at hh ⊢
    constructor
    · rintro ⟨h₁,h₂⟩
      refine exp_ext (by rw [idx_left,h₂]) ?_
      rw [idx_right]
      simp only [h₂,neg_mul,← Nat.cast_mul] at h₁ hh
      omega
    · rintro rfl
      simp only [idx_left,idx_right,and_true,neg_mul,← Nat.cast_mul]
      omega
  simp only [ht]

end J2.Cover
