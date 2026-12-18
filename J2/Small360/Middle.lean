module

public import J2.Small360.Shift

/-! # The centred first moment vanishes and the two even moments survive -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L : K} {b : ℕ}
variable {w c t : K}
open Poles.Square

omit [CharZero K] in
theorem middle_coeff (h : EndForm 2 3 3 2 A B u L) (hd : R.degree < 6)
    (hv : A ∣ X*B-R) : R.coeff 5 = 0 := by
  obtain ⟨T,hT⟩ := hv
  have ha : A.natDegree = 6 := h.da
  have hb : B.natDegree = 9 := h.db
  have hl := quotient_bound ha (by decide) (n := 4)
    (by rw [natDegree_mul X_ne_zero (ne_zero_of_natDegree_gt (by omega : 0 < B.natDegree)),natDegree_X,hb])
    hd hT
  have hA (j : ℕ) (hj : j = 1 ∨ j = 3 ∨ j = 5 ∨ 6 < j) : A.coeff j = 0 := by
    rcases le_or_gt j 6 with ht|ht
    · exact h.first j ht (by omega)
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hB (j : ℕ) (hj : j = 4 ∨ j = 6 ∨ j = 8) : B.coeff j = 0 :=
    h.second j (by omega) (by omega)
  have hR := (degree_lt_iff_coeff_zero R 6).mp hd
  have ht (j : ℕ) (hj : 4 < j) : T.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hn : A.coeff 6 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree))
  have e9 := congrArg (fun p : K[X] => p.coeff 9) hT
  have e7 := congrArg (fun p : K[X] => p.coeff 7) hT
  have e5 := congrArg (fun p : K[X] => p.coeff 5) hT
  simp only [coeff_sub,coeff_X,coeff_product,Finset.sum_range_succ] at e9 e7 e5
  norm_num at e9 e7 e5
  simp (disch := decide) only [hA,hB,hR,ht,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    at e9 e7 e5
  have h₃ : T.coeff 3 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -e9
  rw [h₃] at e7
  have h₁ : T.coeff 1 = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -e7
  rw [h₃,h₁] at e5
  linear_combination -e5

theorem three_terms {j : ℕ} (h : EndForm 2 3 3 2 A B u L)
    (hu : u ≠ 0) (hn : L ≠ 0) (hc : c ≠ 0) (hj : j ≤ 2)
    (hr : Amplitude A (C c*(X^j*B)) w) : w ≠ 0 ↔ j ≠ 1 := by
  have hv := hr.scale c⁻¹
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at hv
  have ha : A.natDegree = 6 := h.da
  obtain ⟨R,hd,h₅,hw⟩ := amp_term hv ha
  constructor
  · intro h₀ hh
    subst j
    rw [pow_one] at hw
    rw [middle_coeff h hd hw] at h₅
    exact (mul_ne_zero (mul_ne_zero (inv_ne_zero hc) h₀) (by
      rw [show A.coeff 6 = _ from h.leadA]
      exact pow_ne_zero _ hu)) h₅.symm
  intro h₁ he
  rw [he,mul_zero,zero_mul] at h₅
  rcases (show j = 0 ∨ j = 2 by omega) with rfl|rfl
  · rw [pow_zero,one_mul] at hw
    have he := h.triple hu hn hd (v := 0) (by rw [zero_mul]; exact h₅) hw
    norm_num [hn] at he
  exact h.quadratic hn hd h₅ hw

end J2.Small360
