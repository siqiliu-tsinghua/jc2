module

public import J2.RationalMinors.Side
public import J2.ExtraTwentyThree.Focus

/-! # The second determinant shifts by 120 through the intermediate side -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.SideMinor
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {M L : ℕ → K[X]} {f g : K[X]} {a : K} {j : ℕ}

open ExtraTwentyThree

omit [CharZero K] [IsAlgClosed K] in
/-- After removing the individual powers, every entry is accurate through
degree 17. In the second determinant the common shift is 120. -/
theorem shift_det (hc : a ≠ 0)
    (hr : ∀ j ≤ 2, X^(58+2*j+18) ∣ M j - X^(58+2*j)*(C a*L j))
    (hd : X^17 ∣ (principal L 2).det) (hn : (principal L 2).det.coeff 17 ≠ 0) :
    X^137 ∣ (principal M 2).det ∧ (principal M 2).det.coeff 137 ≠ 0 := by
  obtain ⟨A,hA⟩ := hr 0 (by decide)
  obtain ⟨B,hB⟩ := hr 1 (by decide)
  obtain ⟨D,hD⟩ := hr 2 (by decide)
  let T := C a*L 0*D + C a*L 2*A - 2*C a*L 1*B + X^18*(A*D-B^2)
  obtain ⟨U,hU⟩ := hd
  rw [hU,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero] at hn
  have he : (principal M 2).det = X^137*(C a^2*U+X*T) := by
    rw [second_det,sub_eq_iff_eq_add.mp hA,sub_eq_iff_eq_add.mp hB,sub_eq_iff_eq_add.mp hD]
    rw [second_det] at hU
    unfold T
    linear_combination X^120*C a^2*hU
  rw [he]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  simp [hc,hn]

omit [CharZero K] [IsAlgClosed K] in
theorem congr_at (ha : a ≠ 0)
    (hz : ∀ i < 58+2*j, f.coeff i = 0)
    (he : ∀ i < 18, g.coeff i = a*f.coeff (i+(58+2*j))) :
    X^(58+2*j+18) ∣ f-X^(58+2*j)*(C a⁻¹*g) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [coeff_sub,coeff_X_pow_mul']
  split
  · rw [coeff_C_mul,he _ (by omega),Nat.sub_add_cancel (by omega),inv_mul_cancel_left₀ ha,sub_self]
  · rw [hz _ (by omega),sub_zero]

end J2.ThreeEightyFour.SideMinor
