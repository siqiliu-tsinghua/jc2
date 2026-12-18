module

public import J2.Bridge360.Diagonals
public import J2.Bridge360.Readings

/-! # The two residue contributions force the corrected ninth row -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V B R W H T G : Plane K} {z b v J : K} {f F : K[X]} {i j m k : ℕ} {M : ℕ → ℕ → K}
variable {D : ℕ → K[X]} {g : K[X]} {n : ℕ}

def Match (D : ℕ → K[X]) (M : ℕ → ℕ → K) : Prop :=
  ∀ i l n, i+l = 10 → 7 ≤ i → i ≤ 9 → n < 10 →
    (D (l+n)).coeff n = -M i (l+n)

private theorem product_left (h : Samples P Q M) (t : Seventeen.Marked 24 P Q f J)
    (m : Match D M) (hn : n < 10) :
    (diagonal D 3*diagonal D 1).coeff n = M 7 3*M 9 (1+n) := by
  obtain ⟨_,_,_,p⟩ := t.site
  rw [Seventeen.convolution,Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [diagonal_coeff D _ (by decide),diagonal_coeff D _ (by omega),
      m 7 3 0 rfl le_rfl (by decide) (by decide),Nat.sub_zero,
      m 9 1 n rfl (by decide) le_rfl hn,neg_mul_neg]
  intro j hj hne
  rw [Finset.mem_range] at hj
  rw [diagonal_coeff D _ (by omega),m 7 3 j rfl le_rfl (by decide) (by omega),
    LongSeventeen.early h.values p (by decide) (by omega : 3+j ≤ 12) (by omega),neg_zero,zero_mul]

private theorem product_right (h : Samples P Q M) (t : Seventeen.Marked 24 P Q f J)
    (m : Match D M) (hq : M 7 2 = 0) (hn : n < 10) (hl : 7 ≤ n) :
    (diagonal D 2*diagonal D 2).coeff n = if n = 8 then (M 8 6)^2 else 0 := by
  obtain ⟨_,_,_,p⟩ := t.site
  have hz (j : ℕ) (hj : j < 10) (hs : 3 ≤ j) (ht : j ≠ 4) : (diagonal D 2).coeff j = 0 := by
    rw [diagonal_coeff D _ hj,m 8 2 j rfl (by decide) (by decide) hj]
    by_cases he : j = 3
    · subst j
      exact neg_eq_zero.mpr (LongSeventeen.first_vanish h.values p hq)
    rw [LongSeventeen.early h.values p le_rfl (by omega : 2+j ≤ 12) (by omega),neg_zero]
  rw [Seventeen.convolution,Finset.sum_eq_single_of_mem 4 (Finset.mem_range.mpr (by omega))]
  · split
    · next he =>
        subst n
        change (diagonal D 2).coeff 4*(diagonal D 2).coeff 4 = _
        rw [diagonal_coeff D _ (by decide),m 8 2 4 rfl (by decide) (by decide) (by decide),
          neg_mul_neg,sq]
    rw [hz (n-4) (by omega) (by omega) (by omega),mul_zero]
  intro j hj hne
  rw [Finset.mem_range] at hj
  by_cases he : 3 ≤ j
  · rw [hz j (by omega) he hne,zero_mul]
  rw [hz (n-j) (by omega) (by omega) (by omega),mul_zero]

theorem ninth (h : Samples P Q M) (t : Seventeen.Marked 24 P Q f J)
    (m : Match D M) (hq : M 7 2 = 0) (hg : ∀ j ≤ 14, X^10 ∣ D (j+1) - g * D j) :
    LongSeventeen.Ninth M := by
  obtain ⟨_,_,_,p⟩ := t.site
  have hn := (h.values.nonzero p).2
  have hm (n : ℕ) (hl : 7 ≤ n) (hu : n < 10) :
      M 7 3*M 9 (1+n) = if n = 8 then (M 8 6)^2 else 0 :=
    (product_left h t m hu).symm.trans
      ((balance hg hu (by omega : 2+1+1+n ≤ 14)).trans (product_right h t m hq hu hl))
  exact ⟨hq,(mul_eq_zero.mp (hm 7 le_rfl (by decide))).resolve_left hn,
    hm 8 (by decide) (by decide),(mul_eq_zero.mp (hm 9 (by decide) (by decide))).resolve_left hn⟩

end J2.Bridge360
