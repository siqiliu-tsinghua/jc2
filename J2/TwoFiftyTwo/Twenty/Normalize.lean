module

public import J2.TwoFiftyTwo.Twenty.Mother

/-! # Rescaling the two cubic factors at the marked point -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial

variable {K : Type*} [Field K] {B c θ : K} {L M R S T : Polynomial K}

def unit (B : K) (M : Polynomial K) := C (M.eval B)⁻¹*M.comp (C B*X+C B)

def cubicOp (M T : Polynomial K) :=
  (17+15*X)*M*T-X*(1+X)*derivative M*T-4*X*(1+X)*M*derivative T

theorem unit_zero (hn : M.eval B ≠ 0) : (unit B M).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,unit,eval_mul,eval_C,eval_comp]
  simp [hn]

theorem unit_one (B : K) (M : Polynomial K) :
    (unit B M).coeff 1 = (M.eval B)⁻¹*(derivative M).eval B*B := by
  have he : (unit B M).coeff 1 = (derivative (unit B M)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [he,unit,derivative_mul,derivative_comp]
  simp [mul_assoc,mul_comm B]

theorem unit_degree (B : K) (M : Polynomial K) : (unit B M).natDegree ≤ M.natDegree := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  have ht : (C B*X+C B).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans_eq natDegree_X) (by simp))
  exact (Nat.mul_le_mul_left _ ht).trans_eq (Nat.mul_one _)

theorem unit_op (B : K) (M T : Polynomial K) :
    C B*cubicOp (unit B M) (unit B T) =
      C (M.eval B)⁻¹*C (T.eval B)⁻¹*(op B M T).comp (C B*X+C B) := by
  simp only [unit,cubicOp,op,derivative_mul,derivative_comp,derivative_C,derivative_X,
    derivative_add,mul_comp,add_comp,sub_comp,C_comp,X_comp,ofNat_comp]
  ring

variable [CharZero K]

theorem normalize (hb : B ≠ 0) (hm : M.eval B ≠ 0)
    (hn : c ≠ 0) (he : 2*op B M T = C c) : T.eval B ≠ 0 ∧ cubicOp (unit B M) (unit B T) = 17 := by
  have hh := congrArg (Polynomial.eval B) he
  norm_num [op] at hh
  have ht : T.eval B ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hh
    exact hn (by simpa using hh.symm)
  refine ⟨ht,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hb)
  rw [unit_op]
  apply mul_left_cancel₀ (show (2:Polynomial K) ≠ 0 by norm_num)
  rw [mul_left_comm 2,← show (2*op B M T).comp (C B*X+C B) =
    2*(op B M T).comp (C B*X+C B) by rw [mul_comp,ofNat_comp]; norm_num,he,C_comp]
  rw [← map_mul,← map_mul,← map_ofNat C (n := 17),← map_ofNat C (n := 2),← map_mul,← map_mul]
  congr 1
  rw [← hh]
  field_simp
  ring

omit [CharZero K] in
theorem speed_zero (hb : B ≠ 0) (hm : M.eval B ≠ 0)
    (he : (26*θ+1)*(X^2*M).eval B = 4*B*(derivative (X^2*M)).eval B) :
    26*θ = 7+4*(unit B M).coeff 1 := by
  norm_num [derivative_mul,derivative_pow] at he
  rw [unit_one]
  field_simp
  apply mul_right_cancel₀ (pow_ne_zero 2 hb)
  linear_combination he

end J2.TwoFiftyTwo.Twenty
