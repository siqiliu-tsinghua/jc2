module

public import J2.FourHundred.AxisRecurrence
public import J2.FourHundred.AxisRow1
public import J2.FourHundred.AxisRow2
public import J2.FourHundred.AxisRow4
public import J2.FourHundred.AxisRow5

/-! # Reading the eight forbidden coefficients of the second row -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

theorem tail (f v : K[X]) (i : ℕ) (hi : i < 8) :
    ((1:K[X])*f.comp (X^3*v)).coeff (i+1) =
      f.coeff 1*cell v (i+1) 3+f.coeff 2*cell (v^2) (i+1) 6 := by
  have hs : Agree 9 (1*f.comp (X^3*v))
      (C (f.coeff 0)+C (f.coeff 1)*(X^3*v)+C (f.coeff 2)*(X^6*v^2)) := by
    rw [composed_step,one_mul,composed_step v,composed_step (v*v)]
    refine ⟨v*v*v*f.divX.divX.divX.comp (X^3*v),?_⟩
    rw [coeff_divX,coeff_divX,coeff_divX]
    ring
  rw [hs.coeff (by omega : i+1 < 9),coeff_add,coeff_add,coeff_C,ite_eq_right (by omega),
    zero_add,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul']
  rfl

namespace Series
variable (h : Series s p q w v f)
include h

theorem late (i : ℕ) (hi : i < 8) :
    (w^5).coeff (i+16) + f.coeff 1*(w^4).coeff (i+13) +
    f.coeff 3*(w^2).coeff (i+7) + f.coeff 4*w.coeff (i+4) +
    f.coeff 6*cell v (i+1) 3 + f.coeff 7*cell (v^2) (i+1) 6 = 0 := by
  have he := h.shape.coeff (show i+16 < 24 by omega)
  rw [coeff_eq_zero_of_natDegree_lt (h.dq.trans_lt (by omega)),
    project_coeff h.inverse _ 4 (by omega : i+13+3 < 24),
    project_coeff h.inverse _ 3 (by omega : i+10+3 < 24),
    project_coeff h.inverse _ 2 (by omega : i+7+3 < 24),
    project_coeff h.inverse _ 1 (by omega : i+4+3 < 24),
    project_coeff h.inverse _ 0 (by omega : i+1+3 < 24),pow_zero,tail _ _ i hi,
    pow_one,h.cubic.coeff (by omega : i+10 < 24),
    coeff_eq_zero_of_natDegree_lt (h.dp.trans_lt (by omega : 9 < i+10))] at he
  simp only [coeff_divX] at he
  rw [coeff_zero_eq_eval_zero,h.unit] at he
  linear_combination -he

variable [CharZero K] {D : Params K}

theorem constraints (t : Fits D p) :
    D.r = 0 ∧ (D.l = 0 ∨ D.m = 0) := by
  have hc := (Row4.checked t (h.power 4)).c13
  rw [h.four_gap] at hc
  have hd := h.late 0 (by decide)
  norm_num [cell,h.four_gap,h.two_gap,h.one_gap,(Row5.checked t (h.power 5)).c16] at hd
  have hp : D.l*D.r = 0 := by linear_combination -9*hc/4
  have hr : D.r = 0 := by
    rcases mul_eq_zero.mp hp with hl|hr
    · rw [hl] at hd
      apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination 9*hd/5
    exact hr
  refine ⟨hr,?_⟩
  rw [hr] at hd
  have he : D.l^2*D.m = 0 := by linear_combination -27*hd/5
  simpa using he

end Series

end J2.FourHundred.Axis
