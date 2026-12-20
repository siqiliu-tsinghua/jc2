module

public import J2.FourHundred.FifteenThreeEdgeRows

/-! # Eliminating the four gaps below the highest line -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace System

variable [CharZero K] (h : System P Q J)
include h

omit [CharZero K] in
theorem sharp : entry P 4 1 ≠ 0 := by
  intro he
  apply h.row_12_0
  rw [he,mul_zero,zero_mul]

theorem q45 : entry Q 4 5 = 5/3*entry P 4 1 := by
  linear_combination h.row_4_10 / 9

theorem q80 : entry Q 8 0 = 5/9*entry P 4 1^2 := by
  have e := h.row_8_5
  rw [h.q45] at e
  linear_combination e / 18

theorem gap_one : entry P 3 2 = 0 ∧ entry Q 3 6 = 0 ∧ entry Q 7 1 = 0 := by
  have hi : entry Q 3 6 = 5/3*entry P 3 2 := by linear_combination h.row_3_11 / 6
  have hj : entry Q 7 1 = 10/9*entry P 4 1*entry P 3 2 := by
    have e := h.row_7_6
    rw [hi,h.q45] at e
    linear_combination e / 15
  have e := h.row_11_1
  rw [hj,h.q80] at e
  have he : entry P 3 2 = 0 := by
    apply (mul_eq_zero.mp (show entry P 4 1^2*entry P 3 2 = 0 from by
      linear_combination 9*e/40)).resolve_left (pow_ne_zero _ h.sharp)
  simp [hi,hj,he]

theorem gap_two : entry P 2 3 = 0 ∧ entry Q 2 7 = 0 ∧ entry Q 6 2 = 0 := by
  obtain ⟨hp,_,_⟩ := h.gap_one
  have hi : entry Q 2 7 = 5/3*entry P 2 3 := by linear_combination h.row_2_12 / 3
  have hj : entry Q 6 2 = 10/9*entry P 4 1*entry P 2 3 := by
    have e := h.row_6_7
    rw [hi,h.q45,hp] at e
    linear_combination e / 12
  have e := h.row_10_2
  rw [hj,h.q80,hp] at e
  have he : entry P 2 3 = 0 := by
    apply (mul_eq_zero.mp (show entry P 4 1^2*entry P 2 3 = 0 from by
      linear_combination 9*e/35)).resolve_left (pow_ne_zero _ h.sharp)
  simp [hi,hj,he]

theorem gap_four : entry P 4 0 = 0 ∧ entry Q 0 9 = 0 ∧ entry Q 4 4 = 0 := by
  obtain ⟨hp,hi,hj⟩ := h.gap_one
  have hu := h.gap_two.1
  have hv : entry Q 0 9 = 0 := by linear_combination -h.row_0_14 / 3
  have ht : entry Q 4 4 = 5/3*entry P 4 0 := by
    have e := h.row_4_9
    rw [hp,hi,hu,hv] at e
    linear_combination e / 6
  have e := h.row_8_4
  rw [hj,hu,h.q45,ht] at e
  have he : entry P 4 0 = 0 := by
    apply (mul_eq_zero.mp (show entry P 4 1*entry P 4 0 = 0 from by
      linear_combination -3*e/50)).resolve_left h.sharp
  simp [he,hv,ht]

theorem gap_seven : entry P 1 3 = 0 := by
  obtain ⟨hp,hi,hj⟩ := h.gap_one
  obtain ⟨hu,hk,hl⟩ := h.gap_two
  obtain ⟨hw,hv,ht⟩ := h.gap_four
  have h₁ : entry Q 1 7 = 5/3*entry P 1 3 := by
    have e := h.row_1_12
    rw [hv] at e
    linear_combination -e / 3
  have h₂ : entry Q 5 2 = 10/9*entry P 4 1*entry P 1 3 := by
    have e := h.row_5_7
    rw [h.q45,ht,hi,hu,hk,hp,hw,h₁] at e
    linear_combination e / 6
  have e := h.row_9_2
  rw [h.q80,hj,hu,hl,hp,hw,h₂] at e
  apply (mul_eq_zero.mp (show entry P 4 1^2*entry P 1 3 = 0 from by
    linear_combination 9*e/25)).resolve_left (pow_ne_zero _ h.sharp)

end System

end J2.FourHundred.FifteenThree
