module

public import J2.Twisted.Rows
public import J2.Double.CubicFactor

/-! # The common fiber of the centered sextic and its three-halves power -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Linear
open Polynomial Twisted Double.Cubic

variable {K : Type*} [Field K] {S T L : Plane K} {m : Polynomial K} {A B D : K}

structure Root (s r l ds dr dl : K) : Prop where
  u : s^2+2*r = 0
  v : 2*s^3+6*s*r+3*l = 0
  dv : 6*s^2*ds+6*(ds*r+s*dr)+3*dl = 0

def At (b c d e f z : K) : Prop :=
  Root (z^3+b*z+c) (d*z^2+e*z+f) (d^2*z+2*d*e) (3*z^2+b) (2*d*z+e) (d^2)

theorem root {z : K}
    (h₁ : (border (S^2+MvPolynomial.C (2:K)*T)).eval z = 0)
    (h₂ : (border (plus S T L)).eval z = 0)
    (h₃ : (derivative (border (plus S T L))).eval z = 0) :
    Root ((border S).eval z) ((border T).eval z) ((border L).eval z)
      ((derivative (border S)).eval z) ((derivative (border T)).eval z)
      ((derivative (border L)).eval z) := by
  norm_num [plus,derivative_mul,derivative_pow,map_ofNat,eval_ofNat] at h₁ h₂ h₃
  exact ⟨by linear_combination h₁,by linear_combination h₂,by linear_combination h₃⟩

local notation "b" => slice S 1
local notation "c" => slice S 0
local notation "d" => slice T 2
local notation "e" => slice T 1
local notation "f" => slice T 0

theorem fiber (g : Twisted.Small S T L 3 X m A B D) (h : Base S T L) :
    At (eval 0 b) (eval 0 c) (eval 0 d) (eval 0 e) (eval 0 f) (m.eval 0) := by
  have hs : border S = X^3+C (eval 0 b)*X+C (eval 0 c) := by
    ext n
    rw [← slice_border,coeff_add,coeff_add,coeff_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hn : n ≤ 3
    · interval_cases n <;> simp [h.s2,h.s_top]
    rw [h.s_high (by omega),eval_zero,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),zero_add,zero_add]
  have ht : border T = C (eval 0 d)*X^2+C (eval 0 e)*X+C (eval 0 f) := by
    ext n
    rw [← slice_border,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp
    rw [h.t_high (by omega),eval_zero,ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),zero_add,zero_add]
  have hl : border L = C ((eval 0 d)^2)*X+C (2*eval 0 d*eval 0 e) := by
    ext n
    rw [← slice_border,coeff_add,coeff_C_mul_X,coeff_C]
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [h.ell1,h.ell0,eval_ofNat]
    rw [h.l_high (by omega),eval_zero,ite_eq_right (by omega),ite_eq_right (by omega),zero_add]
  obtain ⟨h₁,h₂,h₃⟩ := g.mark (by simp)
  have hr := root h₁ h₂ h₃
  norm_num [hs,ht,hl,derivative_mul,derivative_pow,eval_ofNat] at hr
  unfold At
  convert hr using 1
  ring

end J2.Sixfold.Linear
