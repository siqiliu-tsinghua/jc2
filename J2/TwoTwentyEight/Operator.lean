module

public import J2.TwoTwentyEight.Mother
public import J2.Univariate.Euler

/-! # The six Euler terms of the normalized clock -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {a b : K}

def quadratic (a b : K) : Polynomial K := 1 + C a*X + C b*X^2

def drift (a b : K) (T : Polynomial K) :=
  X^1*eulerOp 34 4 T - eulerOp 17 4 T +
    C a*(X^2*eulerOp 33 4 T - X^1*eulerOp 16 4 T) +
    C b*(X^3*eulerOp 32 4 T - X^2*eulerOp 15 4 T)

omit [CharZero K] [IsAlgClosed K] in
theorem drift_eq (a b : K) (T : Polynomial K) :
    drift a b T = 17*derivative (span K)*quadratic a b*T-
      span K*derivative (quadratic a b)*T-4*span K*quadratic a b*derivative T := by
  unfold span quadratic drift eulerOp
  simp only [derivative_mul,derivative_sub,derivative_one,derivative_add,derivative_C,
    derivative_X,derivative_pow]
  norm_num [map_ofNat]
  ring

theorem Mother.normal (hm : Mother f M) (h : Twin P Q R f J) :
    ∃ a b : K, ∃ V : Polynomial K, b ≠ 0 ∧ M = C b⁻¹*quadratic a b ∧
      V.natDegree = 8 ∧ drift a b V = 1 := by
  obtain ⟨T,hd,he⟩ := hm.clock h
  let c := M.coeff 0
  have hc : c ≠ 0 := by simpa only [c,coeff_zero_eq_eval_zero] using hm.left
  let a := c⁻¹*M.coeff 1
  let b := c⁻¹
  have hu : C c*quadratic a b = M := by
    have ht := hm.monic.coeff_natDegree
    rw [hm.degree] at ht
    conv_rhs => rw [M.as_sum_range_C_mul_X_pow]
    rw [hm.degree]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,quadratic,mul_add,
      mul_one,← mul_assoc,← map_mul,show c*a = M.coeff 1 by
        rw [show a = c⁻¹*M.coeff 1 from rfl,mul_inv_cancel_left₀ hc],
      show c*b = 1 from mul_inv_cancel₀ hc,map_one,c]
    ring
  refine ⟨a,b,C c*T,inv_ne_zero hc,by rw [show b⁻¹ = c from inv_inv c,hu],
    by rw [natDegree_C_mul hc,hd],?_⟩
  rw [drift_eq,derivative_C_mul]
  rw [← hu,derivative_C_mul] at he
  linear_combination he

end J2.TwoTwentyEight
