module

public import J2.Eight360.Rows

/-! # Normalization of a positive fibre over characteristic seventeen -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

namespace Small
open Eightfold.Mother TripleClock
variable {K : Type*} [Field K] [CharP K 17] {M R : K[X]} {k l a t d : K}
variable {z w : K}

theorem normalized (hd : M.natDegree+3*R.natDegree = 9)
    (hM : M.eval 0 = 1) (hR : R.eval 0 = 1)
    (he : clockOp (X*(X-1)) M R = C d)
    (hk : label k) (hl : label l) (hb : k+l*(M.eval 1)^2 = 0) : False := by
  have h₀ := congrArg (eval 0) he
  have h₁ := congrArg (eval 1) he
  simp [clockOp,derivative_mul,hM,hR] at h₀ h₁
  have hv : M.eval 1 * R.eval 1 = -1 := by grind only
  have ht := ratio hk hl (t := R.eval 1) (by grind only)
  have hm : M.natDegree ≠ 0 := by
    intro h
    obtain ⟨a,ha⟩ := natDegree_eq_zero.mp h
    rw [← ha,eval_C] at hM hv
    unfold avoid at ht
    grind only
  have hr : R.natDegree ≠ 0 := by
    intro h
    obtain ⟨a,ha⟩ := natDegree_eq_zero.mp h
    unfold avoid at ht
    rw [← ha,eval_C] at hR ht
    grind only
  have hz : R.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hR]
  have hp : R = poly (R.coeff 1) (R.coeff 2) := by
    conv_lhs => rw [R.as_sum_range_C_mul_X_pow' (show R.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ,hz,poly]
    ring
  have hu := congrArg (eval 1) hp
  simp [poly] at hu
  rcases (show R.natDegree = 1 ∨ R.natDegree = 2 by omega) with h|h
  · have h₂ : R.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h₃ : R = poly (R.eval 1 - 1) 0 := by
      rw [show R.eval 1 - 1 = R.coeff 1 by rw [hu,h₂]; ring,← h₂]
      exact hp
    rw [h₃] at he
    exact first ht (by omega) hM he
  have h₃ : R = poly (R.coeff 1) (R.eval 1-1-R.coeff 1) := by
    rw [show R.eval 1-1-R.coeff 1 = R.coeff 2 by rw [hu]; ring]
    exact hp
  rw [h₃] at he
  exact second ht (by omega) hM he

theorem impossible (hm : M.natDegree+3*R.natDegree = 9) (hd : d ≠ 0)
    (he : clockOp ((X-C z)*(X-C w)) M R = C d)
    (hk : label k) (hl : label l)
    (hb : k*(z-w)^3*(M.eval z)^2 = l*(w-z)^3*(M.eval w)^2) : False := by
  have h := congrArg (eval z) he
  simp [clockOp,derivative_mul] at h
  have h₁ : z ≠ w := by rintro rfl; simp at h; exact hd h.symm
  have h₂ : M.eval z ≠ 0 := by rintro h'; simp [h'] at h; exact hd h.symm
  have h₃ : R.eval z ≠ 0 := by rintro h'; simp [h'] at h; exact hd h.symm
  let Y := C (w-z)*X+C z
  let a := (M.eval z)⁻¹
  let b := (R.eval z)⁻¹
  have ha := inv_ne_zero h₂
  have haux := inv_ne_zero h₃
  have hu : w-z ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hy : Y.natDegree = 1 := by rw [show Y = _ from rfl,natDegree_add_C,natDegree_C_mul_X _ hu]
  have hz : ((X-C z)*(X-C w)).comp Y = C ((w-z)^2)*(X*(X-1)) := by
    simp only [Y,mul_comp,sub_comp,C_comp,X_comp,map_pow,map_sub]
    ring
  have ht := Eight351.Cert.change_variable he (b := w-z) (Y := Y) (by simp [Y,derivative_mul])
  rw [hz] at ht
  apply normalized (d := a*b*(d*(w-z))/(w-z)^2)
      (M := C a*M.comp Y) (R := C b*R.comp Y) _ _ _ _ hk hl
  · simp [a,Y]
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 3 (sub_ne_zero.mpr h₁))
    linear_combination hb
  · rw [natDegree_C_mul ha,natDegree_C_mul haux,natDegree_comp,natDegree_comp,hy,mul_one,mul_one]
    exact hm
  · simp [a,Y,h₂]
  · simp [b,Y,h₃]
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hu))
  rw [← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hu),map_mul,map_mul]
  simp only [clockOp,derivative_mul,derivative_C] at ht ⊢
  linear_combination C a*C b*ht

end Small

end J2.Eight360
