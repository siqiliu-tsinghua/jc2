module

public import J2.Univariate.Clock

/-! # Preservation of root orders under a change with nonvanishing derivative -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g : Polynomial K} {z : K}

theorem order_pow (hf : f ≠ 0) (n : ℕ) :
    (f^n).rootMultiplicity z = n*f.rootMultiplicity z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),ih,Nat.succ_mul]

theorem simple_order (hr : f.eval z = 0) (hd : (derivative f).eval z ≠ 0) :
    f.rootMultiplicity z = 1 := by
  have hn : f ≠ 0 := fun h => hd (by simp [h])
  have hp := (rootMultiplicity_pos hn).mpr (show f.IsRoot z from hr)
  refine le_antisymm (le_of_not_gt fun h => hd ?_) hp
  simpa only [Function.iterate_one,IsRoot] using
    (isRoot_iterate_derivative_of_lt_rootMultiplicity h)

theorem order_comp (hf : f ≠ 0) (hd : (derivative g).eval z ≠ 0) :
    (f.comp g).rootMultiplicity z = f.rootMultiplicity (g.eval z) := by
  obtain ⟨q,he,hq⟩ := order_factor hf (g.eval z)
  have hu : (derivative (g-C (g.eval z))).eval z ≠ 0 := by simpa using hd
  have hu' : g-C (g.eval z) ≠ 0 := fun h => hu (by simp [h])
  have hv : ¬(q.comp g).IsRoot z := by rwa [IsRoot,eval_comp]
  have hv' : q.comp g ≠ 0 := fun h => hv (by rw [h]; simp)
  conv_lhs => rw [he,mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hu') hv'),rootMultiplicity_eq_zero hv,
    order_pow hu',simple_order (by simp) hu,mul_one,add_zero]

theorem order_comp_pow [CharZero K] (hf : f ≠ 0) (hz : z ≠ 0) {m : ℕ} (hm : 0 < m) :
    (f.comp (X^m)).rootMultiplicity z = f.rootMultiplicity (z^m) := by
  have hd : (derivative (X^m)).eval z ≠ 0 := by
    rw [derivative_X_pow,eval_mul,eval_C,eval_X_pow]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hz)
  rw [order_comp hf hd,eval_X_pow]

end J2
