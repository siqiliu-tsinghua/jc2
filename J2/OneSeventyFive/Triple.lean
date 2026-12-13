module

public import J2.Poles.EndForm

/-! # A coefficient forced by the terminal bracket of the triple root -/

@[expose] public section
noncomputable section
namespace J2.OneSeventyFive
open Polynomial
variable {K : Type*} [Field K] [CharZero K] {A B : Polynomial K} {u L : K}

set_option maxHeartbeats 1300000 in
theorem needs_ten (h : EndForm 5 7 3 5 A B u L) (hu : u ≠ 0) (hn : L ≠ 0) :
    A.coeff 10 ≠ 0 := by
  intro h₁₀
  have ha (i : ℕ) (h₀ : i ≠ 0) (h₅ : i ≠ 5) (h₁₅ : i ≠ 15) : A.coeff i = 0 := by
    by_cases hi : 15 < i
    · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hi)
    by_cases he : i = 10
    · exact he ▸ h₁₀
    exact h.first i (by omega) (by omega)
  have hb (i : ℕ) (h' : 21 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (h.db.trans_lt h')
  have h₁₅ : A.coeff 15 = u^5 := h.leadA
  have hj : 5*(A*derivative B)-7*(derivative A*B) = C L := by
    simpa [mul_assoc] using h.eqn
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e₁₀ := congrArg (fun p : Polynomial K => p.coeff 10) hj
  have e₂₅ := congrArg (fun p : Polynomial K => p.coeff 25) hj
  have h₂₁ : B.coeff 21 = u^7 := h.leadB
  have e₁₅ := congrArg (fun p : Polynomial K => p.coeff 15) hj
  have e₂₀ := congrArg (fun p : Polynomial K => p.coeff 20) hj
  have e₃₀ := congrArg (fun p : Polynomial K => p.coeff 30) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₁₀ e₁₅ e₂₅ e₂₀ e₃₀
  norm_num at e₀ e₁₀ e₁₅ e₂₅ e₂₀ e₃₀
  simp (disch := decide) only [ha,hb,h₁₅,h₂₁,mul_zero,zero_mul,add_zero,zero_add,
    sub_zero] at e₀ e₁₀ e₁₅ e₂₅ e₂₀ e₃₀
  have h₁ : B.coeff 1 ≠ 0 := fun he => hn (by simpa [he] using e₀.symm)
  have h₁₆ : B.coeff 16 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    linear_combination -1/25*e₃₀
  rw [h₁₆] at e₁₅ e₂₀
  have h₀ : A.coeff 0 ≠ 0 := fun he => hn (by simpa [he] using e₀.symm)
  have h₅ : A.coeff 5 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero h₀ (pow_ne_zero 7 hu))
    linear_combination u^5/70*e₁₀ + 11*A.coeff 0/700*e₂₅ - A.coeff 5/1050*e₂₀
  rw [h₅] at e₁₅
  apply mul_ne_zero (pow_ne_zero 5 hu) h₁
  linear_combination -1/100*e₁₅

end J2.OneSeventyFive
