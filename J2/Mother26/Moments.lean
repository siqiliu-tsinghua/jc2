module

public import J2.Mother26.Seventeen
public import J2.Approx.DoubleWidth
public import J2.TwoRows.Exterior
public import J2.Residue.Passage
public import J2.MomentOrder.Ceiling

/-! # A nonzero second Hankel determinant in degree 34

The ordinary residue vanishes on the whole table. The first moment
then has degree exactly 17. Its square accounts for the entire determinant. -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open Polynomial Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T : Plane K} {f : K[X]} {a J : K}

theorem Frame.ordinary_zero (h : Frame P Q f a J) (hr : Table P Q R 64 96 1)
    (i : ℕ) : entry R i 63 = 0 := by
  by_cases hi : i ≤ 16
  · exact h.before hr hi
  by_cases hm : i ≤ 33
  · apply hr.gap (by decide) h.source (by decide) (E' := 32) (F' := 48)
      (by decide) (by decide) (by decide) (u := 33-i) (by omega)
    omega
  by_contra hn
  have hu := hr.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_idx,dir_one,dir_zero] at hu
  omega

theorem Frame.moments (h : Frame P Q f a J) :
    ∃ R T, Table P Q R 64 96 1 ∧ Table P (y K*Q) T 64 97 1 ∧
      (∀ i, entry R i 63 = 0) ∧ entry T 17 63 ≠ 0 := by
  have hm : MonicY P 64 := Approx.monic_level h.leftHigh (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  obtain ⟨R,hr⟩ := Residue.table hm (by decide) (γ := 1) (by decide)
    h.leftHigh (n := 96) h.rightHigh
  obtain ⟨T,ht⟩ := MomentOrder.moment_table hr (by decide) (by decide) 1
  rw [pow_one] at ht
  exact ⟨R,T,hr,ht,h.ordinary_zero hr,h.pulse hr ht (h.ordinary_zero hr 17)⟩

open TwoRows

theorem Frame.hit (h : Frame P Q f a J) : Hit P Q 64 34 := by
  obtain ⟨R,T,hr,ht,hz,hn⟩ := h.moments
  have hp : MomentOrder.Prefix P Q 64 96 1 1 := by
    intro p hp
    have h0 : p = 0 := by omega
    subst p
    exact ⟨R,by simpa using hr,hz⟩
  have hd : (slice T 63).natDegree ≤ 17 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [slice_coeff]
    by_contra hu
    have hs : Table P (y K^1*Q) T 64 (1+96) 1 := by simpa using ht
    have := MomentOrder.ceiling hr (by decide) h.source (by decide)
      (E' := 32) (F' := 48) (by decide) (by decide) (by decide) hp hs hu
    omega
  have hf : slice R 63 = 0 := by ext i; rw [slice_coeff,hz,coeff_zero]
  obtain ⟨U,hu⟩ := MomentOrder.moment_table hr (by decide) (by decide) 2
  rw [sq,mul_assoc] at hu
  refine ⟨_,_,_,mark hr,mark ht,mark hu,?_⟩
  change (slice R 63 * _ - slice T 63 * slice T 63).coeff (17+17) ≠ 0
  rw [hf,zero_mul,zero_sub,coeff_neg,coeff_mul_add_eq_of_natDegree_le hd hd,slice_coeff]
  exact neg_ne_zero.mpr (mul_ne_zero hn hn)

end J2.Mother26
