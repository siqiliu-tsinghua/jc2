module

public import J2.OneEighty.QuintSystem
public import J2.Poles.EndForm

/-! # Reading the quintuple terminal bracket -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial
variable {K : Type*} [Field K] {A B : Polynomial K} {u L : K}

theorem EndForm.normalize {r s k b : ℕ} (h : EndForm r s k b A B u L) (hu : u ≠ 0) :
    EndForm r s k b (A*C (u^r)⁻¹) (B*C (u^s)⁻¹) 1 (L*(u^r)⁻¹*(u^s)⁻¹) := by
  refine ⟨(natDegree_mul_C (inv_ne_zero (pow_ne_zero _ hu))).trans h.da,
    (natDegree_mul_C (inv_ne_zero (pow_ne_zero _ hu))).trans h.db,?_,?_,?_,?_,?_⟩
  · rw [coeff_mul_C,h.leadA,mul_inv_cancel₀ (pow_ne_zero _ hu),one_pow]
  · rw [coeff_mul_C,h.leadB,mul_inv_cancel₀ (pow_ne_zero _ hu),one_pow]
  · intro j hj hd
    rw [coeff_mul_C,h.first j hj hd,zero_mul]
  · intro j hj hd
    rw [coeff_mul_C,h.second j hj hd,zero_mul]
  rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
  linear_combination C (u^r)⁻¹*C (u^s)⁻¹*h.eqn

namespace OneEighty.Quint

theorem gapA (h : EndForm 4 5 5 4 A B u L) (i : ℕ) (hi : ¬ (i ≤ 20 ∧ 4 ∣ i)) :
    A.coeff i = 0 := by
  by_cases he : 20 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt he)
  exact h.first i (by omega) (by omega)

theorem gapB (h : EndForm 4 5 5 4 A B u L) (i : ℕ) (hi : ¬ (i ≤ 25 ∧ 4 ∣ i-1 ∧ 0 < i)) :
    B.coeff i = 0 := by
  by_cases he : 25 < i
  · exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt he)
  exact h.second i (by omega) (by omega)

variable [CharZero K]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3500 in
theorem read (h : EndForm 4 5 5 4 A B 1 L) (hn : L ≠ 0) :
    System (A.coeff 16) (A.coeff 12) (A.coeff 8) (A.coeff 4) (A.coeff 0)
      (B.coeff 21) (B.coeff 17) (B.coeff 13) (B.coeff 9) (B.coeff 5) (B.coeff 1) ∧ A.coeff 0 ≠ 0 := by
  have hj : 4*(A*derivative B)-5*(derivative A*B) = C L := by
    simpa [mul_assoc] using h.eqn
  have ha : A.coeff 20 = 1 := h.leadA.trans (one_pow _)
  have hb : B.coeff 25 = 1 := h.leadB.trans (one_pow _)
  have e0 := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e4 := congrArg (fun p : Polynomial K => p.coeff 4) hj
  have e8 := congrArg (fun p : Polynomial K => p.coeff 8) hj
  have e12 := congrArg (fun p : Polynomial K => p.coeff 12) hj
  have e16 := congrArg (fun p : Polynomial K => p.coeff 16) hj
  have e20 := congrArg (fun p : Polynomial K => p.coeff 20) hj
  have e24 := congrArg (fun p : Polynomial K => p.coeff 24) hj
  have e28 := congrArg (fun p : Polynomial K => p.coeff 28) hj
  have e32 := congrArg (fun p : Polynomial K => p.coeff 32) hj
  have e36 := congrArg (fun p : Polynomial K => p.coeff 36) hj
  have e40 := congrArg (fun p : Polynomial K => p.coeff 40) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e0 e4 e8 e12 e16 e20 e24 e28 e32 e36 e40
  norm_num at e0 e4 e8 e12 e16 e20 e24 e28 e32 e36 e40
  simp (disch := decide) only [gapA h,gapB h,ha,hb,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,one_mul,mul_one] at e0 e4 e8 e12 e16 e20 e24 e28 e32 e36 e40
  refine ⟨?_,fun hz => hn (by simpa [hz] using e0.symm)⟩
  constructor
  · linear_combination e40/4
  · linear_combination e36/4
  · linear_combination e32/4
  · linear_combination e28/4
  · linear_combination e24/4
  · linear_combination e20/4
  · linear_combination e16/4
  · linear_combination e12/4
  · linear_combination e8/4
  · linear_combination e4/4

end OneEighty.Quint
end J2
