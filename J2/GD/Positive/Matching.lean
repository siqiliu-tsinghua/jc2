module

public import J2.GD.Positive.Power

/-! # Agreement of two powers given the highest coefficients, without monicity -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] [CharZero K] {f g : Polynomial K} {n D : ℕ}

/-- Two degree-D roots with the same n-th power through the constant term of
the positive part necessarily have the same power everywhere. -/
theorem power_unique (hn : 0 < n) (hd : f.natDegree = D) (hp : 0 < D)
    (hl : (f^n-g^n).natDegree < (n-1)*D) : f^n = g^n := by
  have hlt : (f^n-g^n).natDegree < n*D :=
    hl.trans (Nat.mul_lt_mul_of_pos_right (by omega) hp)
  have hf : (f^n).natDegree = n*D := by rw [natDegree_pow,hd]
  have he : (g^n).natDegree = n*D := by
    rcases lt_or_ge (g^n).natDegree (n*D) with h|h
    · rw [natDegree_sub_eq_left_of_natDegree_lt (h.trans_eq hf.symm),hf] at hlt
      omega
    by_contra! hne
    rw [natDegree_sub_eq_right_of_natDegree_lt (hf.trans_lt (lt_of_le_of_ne h (Ne.symm hne)))]
      at hlt
    omega
  have hc : f.leadingCoeff^n = g.leadingCoeff^n := by
    rw [← leadingCoeff_pow,← leadingCoeff_pow,← coeff_natDegree,← coeff_natDegree,hf,he]
    exact sub_eq_zero.mp (by rw [← coeff_sub,coeff_eq_zero_of_natDegree_lt hlt])
  have hd' : g.natDegree = D := Nat.mul_left_cancel hn ((natDegree_pow _ _).symm.trans he)
  have f₀ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd; omega)
  have g₀ : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd'; omega)
  have hF := monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp f₀)
  have hG := monic_mul_leadingCoeff_inv (leadingCoeff_ne_zero.mp g₀)
  have dF : (f*C f.leadingCoeff⁻¹).natDegree = D := by
    rw [mul_comm,natDegree_C_mul (inv_ne_zero f₀),hd]
  have dG : (g*C g.leadingCoeff⁻¹).natDegree = D := by
    rw [mul_comm,natDegree_C_mul (inv_ne_zero g₀),hd']
  have h₁ := (part_iff (m := n) hn hF (by omega) (by rw [dF]) hF dF).mpr
    (Or.inl (sub_self _))
  have h₂ := (part_iff (m := n) hn hF (by omega) (by rw [dF]) hG dG).mpr
    (Or.inr (by
      rw [mul_pow,mul_pow,← map_pow,← map_pow,inv_pow,inv_pow,hc,← sub_mul,
        mul_comm,natDegree_C_mul (inv_ne_zero (pow_ne_zero n g₀)),← neg_sub,natDegree_neg]
      exact hl))
  have hs := congrArg (fun p : Polynomial K => p^n) (h₁.unique h₂)
  simp only [mul_pow,← map_pow,inv_pow,hc] at hs
  exact mul_right_cancel₀ (C_ne_zero.mpr (inv_ne_zero (pow_ne_zero n g₀))) hs

end J2.GD
