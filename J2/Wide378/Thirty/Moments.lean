module

public import J2.Wide378.Thirty.Nineteen
public import J2.Approx.DoubleWidth
public import J2.TwoRows.Exterior
public import J2.Residue.Passage
public import J2.MomentOrder.Ceiling

/-! # A nonzero second Hankel determinant in degree 38

The ordinary residue vanishes on the whole table. The first moment
then has degree exactly 19. Its square accounts for the entire determinant. -/

@[expose] public section
noncomputable section
namespace J2.Wide378.Thirty
open Polynomial Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T : Plane K} {f : K[X]} {a J : K}

theorem Frame.ordinary_zero (h : Frame P Q f a J) (hr : Table P Q R 72 108 1)
    (i : ℕ) : entry R i 71 = 0 := by
  by_cases hi : i ≤ 18
  · exact h.before hr hi
  by_cases hm : i ≤ 37
  · apply hr.gap (by decide) h.source (by decide) (E' := 36) (F' := 54)
      (by decide) (by decide) (by decide) (u := 37-i) (by omega)
    omega
  by_contra hn
  have hu := hr.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_idx,dir_one,dir_zero] at hu
  omega

theorem Frame.moments (h : Frame P Q f a J) :
    ∃ R T, Table P Q R 72 108 1 ∧ Table P (y K*Q) T 72 109 1 ∧
      (∀ i, entry R i 71 = 0) ∧ entry T 19 71 ≠ 0 := by
  have hm : MonicY P 72 := Approx.monic_level h.leftHigh (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  obtain ⟨R,hr⟩ := Residue.table hm (by decide) (γ := 1) (by decide)
    h.leftHigh (n := 108) h.rightHigh
  obtain ⟨T,ht⟩ := MomentOrder.moment_table hr (by decide) (by decide) 1
  rw [pow_one] at ht
  exact ⟨R,T,hr,ht,h.ordinary_zero hr,h.pulse hr ht (h.ordinary_zero hr 19)⟩

open TwoRows

theorem Frame.hit (h : Frame P Q f a J) : Hit P Q 72 38 := by
  obtain ⟨R,T,hr,ht,hz,hn⟩ := h.moments
  have hp : MomentOrder.Prefix P Q 72 108 1 1 := by
    intro p hp
    have h0 : p = 0 := by omega
    subst p
    exact ⟨R,by simpa using hr,hz⟩
  have hd : (slice T 71).natDegree ≤ 19 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [slice_coeff]
    by_contra hu
    have hs : Table P (y K^1*Q) T 72 (1+108) 1 := by simpa using ht
    have := MomentOrder.ceiling hr (by decide) h.source (by decide)
      (E' := 36) (F' := 54) (by decide) (by decide) (by decide) hp hs hu
    omega
  have hf : slice R 71 = 0 := by ext i; rw [slice_coeff,hz,coeff_zero]
  obtain ⟨U,hu⟩ := MomentOrder.moment_table hr (by decide) (by decide) 2
  rw [sq,mul_assoc] at hu
  refine ⟨_,_,_,mark hr,mark ht,mark hu,?_⟩
  change (slice R 71 * _ - slice T 71 * slice T 71).coeff (19+19) ≠ 0
  rw [hf,zero_mul,zero_sub,coeff_neg,coeff_mul_add_eq_of_natDegree_le hd hd,slice_coeff]
  exact neg_ne_zero.mpr (mul_ne_zero hn hn)

end J2.Wide378.Thirty
