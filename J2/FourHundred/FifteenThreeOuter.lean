module

public import J2.TwoForty.Triple.Angle
public import J2.Residue.SparseVariation
public import J2.Approx.Window

/-! # Allowed powers at a normalized 11/5 angle -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree.Outer
open Polynomial Residue TwoForty.First Cluster

variable {K : Type*} [Field K] {P Q U V : Plane K} {a b c d e f k u v J : K}
  {A B G H : K[X]} {m i j n : ℕ}

def Strip (P : Plane K) (m : ℕ) :=
  ∀ j i, (∀ q : ℕ, 11*m+i ≠ 5*q+11*j) → entry P i j = 0

theorem strip (h : Bound (inward 11 5) P (-((↑(11:ℕ):ℤ)*m))) (a : K) :
    Strip (MvPolynomial.C a*focus 11 5 m P) m := by
  intro j i ht
  rw [entry_scale]
  apply mul_eq_zero_of_right
  by_contra hn
  unfold focus at hn
  obtain ⟨d,hd,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hn)
  have hw := h d hd
  rw [idx_eq_iff,wt_inward] at he
  rw [wt_inward] at hw
  push_cast at he hw
  exact ht (d 0) (by omega)

structure Data (P Q : Plane K) (J : K) : Prop where
  small : Strip P 6
  large : Strip Q 10
  left : entry P 0 6 = 1
  right : entry Q 0 10 = 1
  bracket : localJac 9 15 P Q = MvPolynomial.C J
  nz : J ≠ 0

theorem Strip.row6_0 (h : Strip P 6) :
    border P =
      term 6 (entry P 0 6)+
      term 1 (entry P 0 1) := by
  ext j
  rw [← coeffX_zero]
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 6 ∨ j = 1
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 6 by omega),ite_eq_right (show j ≠ 1 by omega),add_zero]
  exact h j 0 (by omega)

theorem Strip.row6_1 (h : Strip P 6) :
    coeffX P 1 =
      term 2 (entry P 1 2) := by
  ext j
  simp only [coeffX_coeff,term_coeff]
  by_cases he : j = 2
  · rcases he with rfl; norm_num
  simp only [ite_eq_right (show j ≠ 2 by omega)]
  exact h j 1 (by omega)

theorem Strip.row6_2 (h : Strip P 6) :
    coeffX P 2 =
      term 3 (entry P 2 3) := by
  ext j
  simp only [coeffX_coeff,term_coeff]
  by_cases he : j = 3
  · rcases he with rfl; norm_num
  simp only [ite_eq_right (show j ≠ 3 by omega)]
  exact h j 2 (by omega)

theorem Strip.row6_3 (h : Strip P 6) :
    coeffX P 3 =
      term 4 (entry P 3 4) := by
  ext j
  simp only [coeffX_coeff,term_coeff]
  by_cases he : j = 4
  · rcases he with rfl; norm_num
  simp only [ite_eq_right (show j ≠ 4 by omega)]
  exact h j 3 (by omega)

theorem Strip.row6_4 (h : Strip P 6) :
    coeffX P 4 =
      term 5 (entry P 4 5)+
      term 0 (entry P 4 0) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 5 ∨ j = 0
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 5 by omega),ite_eq_right (show j ≠ 0 by omega),add_zero]
  exact h j 4 (by omega)

theorem Strip.row6_7 (h : Strip P 6) :
    coeffX P 7 =
      term 3 (entry P 7 3) := by
  ext j
  simp only [coeffX_coeff,term_coeff]
  by_cases he : j = 3
  · rcases he with rfl; norm_num
  simp only [ite_eq_right (show j ≠ 3 by omega)]
  exact h j 7 (by omega)

theorem Strip.row10_0 (h : Strip Q 10) :
    border Q =
      term 10 (entry Q 0 10)+
      term 5 (entry Q 0 5)+
      term 0 (entry Q 0 0) := by
  ext j
  rw [← coeffX_zero]
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 10 ∨ j = 5 ∨ j = 0
  · rcases he with rfl|rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 10 by omega),ite_eq_right (show j ≠ 5 by omega),ite_eq_right (show j ≠ 0 by omega),add_zero]
  exact h j 0 (by omega)

theorem Strip.row10_1 (h : Strip Q 10) :
    coeffX Q 1 =
      term 6 (entry Q 1 6)+
      term 1 (entry Q 1 1) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 6 ∨ j = 1
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 6 by omega),ite_eq_right (show j ≠ 1 by omega),add_zero]
  exact h j 1 (by omega)

theorem Strip.row10_2 (h : Strip Q 10) :
    coeffX Q 2 =
      term 7 (entry Q 2 7)+
      term 2 (entry Q 2 2) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 7 ∨ j = 2
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 7 by omega),ite_eq_right (show j ≠ 2 by omega),add_zero]
  exact h j 2 (by omega)

theorem Strip.row10_3 (h : Strip Q 10) :
    coeffX Q 3 =
      term 8 (entry Q 3 8)+
      term 3 (entry Q 3 3) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 8 ∨ j = 3
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 8 by omega),ite_eq_right (show j ≠ 3 by omega),add_zero]
  exact h j 3 (by omega)

theorem Strip.row10_4 (h : Strip Q 10) :
    coeffX Q 4 =
      term 9 (entry Q 4 9)+
      term 4 (entry Q 4 4) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 9 ∨ j = 4
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 9 by omega),ite_eq_right (show j ≠ 4 by omega),add_zero]
  exact h j 4 (by omega)

theorem Strip.row10_7 (h : Strip Q 10) :
    coeffX Q 7 =
      term 7 (entry Q 7 7)+
      term 2 (entry Q 7 2) := by
  ext j
  simp only [coeffX_coeff,coeff_add,term_coeff]
  by_cases he : j = 7 ∨ j = 2
  · rcases he with rfl|rfl <;> norm_num
  simp only [ite_eq_right (show j ≠ 7 by omega),ite_eq_right (show j ≠ 2 by omega),add_zero]
  exact h j 7 (by omega)


end J2.FourHundred.FifteenThree.Outer
