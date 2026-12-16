module

public import J2.TwoTwentyEight.PairFactor
public import J2.Univariate.Euler

/-! # The clock in coordinates where the heavy roots are zero and one -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial TwoTwentyEight

variable {K : Type*} [Field K] {f M T : K[X]} {u v : K}

def light (u v : K) := 1+C (u-1-v)*X+C v*X^2

def operator (u v : K) (T : K[X]) :=
  eulerOp (-29) (-7) T +
  X^1*(eulerOp 86 14 T-C (u-v)*eulerOp 28 7 T) +
  X^2*(C (u-1)*eulerOp 57 7 T-C v*eulerOp 84 14 T) +
  X^3*(C v*eulerOp 56 7 T)

theorem operator_eq (u v : K) (T : K[X]) :
    operator u v T = 29*derivative (span K)*light u v*T-
      span K*derivative (light u v)*T-7*span K*light u v*derivative T := by
  simp only [operator,eulerOp,span,light,derivative_mul,derivative_pow,derivative_X,
    map_sub,map_add,derivative_C,derivative_one,map_one]
  norm_num [map_ofNat]
  ring

variable [CharZero K]

theorem endpoint (he : operator u v T = C 29) : u*T.eval 1 = 1 := by
  rw [operator_eq] at he
  have hh := congrArg (eval 1) he
  norm_num [span,light,derivative_mul,derivative_sub] at hh
  linear_combination hh / 29

omit [CharZero K] in
theorem light_eq (hm : M.Monic) (hd : M.natDegree = 2) (hn : M.eval 0 ≠ 0) :
    C (M.eval 0) * light (M.eval 1/M.eval 0) (M.eval 0)⁻¹ = M := by
  have he : M = C (M.coeff 0)+C (M.coeff 1)*X+X^2 := by
    have ht := hm.coeff_natDegree
    rw [hd] at ht
    conv_lhs => rw [M.as_sum_range_C_mul_X_pow]
    simp [hd,Finset.sum_range_succ,ht]
  have hu : M.eval 0*(M.eval 1/M.eval 0-1-(M.eval 0)⁻¹) = M.coeff 1 := by
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hn,mul_one,mul_inv_cancel₀ hn]
    have h₁ : M.eval 1 = M.coeff 0 + M.coeff 1 + 1 := by
      conv_lhs => rw [he]
      simp
    rw [h₁,← coeff_zero_eq_eval_zero]
    ring
  rw [light,mul_add,mul_add,mul_one,← mul_assoc,← map_mul,hu,← mul_assoc,← map_mul,
    mul_inv_cancel₀ hn,C_1,one_mul,← coeff_zero_eq_eval_zero]
  exact he.symm

omit [CharZero K] in
theorem normalize_clock (hm : M.Monic) (hd : M.natDegree = 2) (hn : M.eval 0 ≠ 0)
    (he : 29*derivative (span K)*M*T-span K*derivative M*T-7*span K*M*derivative T = 1) :
    operator (M.eval 1/M.eval 0) (M.eval 0)⁻¹ (29*(C (M.eval 0)*T)) = C 29 := by
  have hx := light_eq hm hd hn
  conv at he => rw [← hx]
  rw [derivative_C_mul] at he
  rw [operator_eq,map_ofNat,derivative_mul,derivative_C_mul,derivative_ofNat]
  linear_combination 29*he

omit [CharZero K] in
theorem eval_eight (hd : T.natDegree = 8) :
    T.eval 1 = T.coeff 0 + T.coeff 1 + T.coeff 2 + T.coeff 3 + T.coeff 4 +
      T.coeff 5 + T.coeff 6 + T.coeff 7 + T.coeff 8 := by
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow]
  simp [hd,Finset.sum_range_succ]

end J2.SixPair
