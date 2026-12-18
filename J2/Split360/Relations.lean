module

public import J2.Split360.Clock

/-! # The residual numerators satisfy incompatible coefficient constraints -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {u v : K} {F G : K[X]}

theorem clock_relation (h : op 3 2 4 u v F=1) (hu : u ≠ 0) : u^2=9*v := by
  have hd : F.natDegree ≤ 2 := op_degree h (by simp) (by
    intro k hk
    exact sub_ne_zero.mpr (by exact_mod_cast (show 3*k+2 ≠ 2*4 by omega)))
  have h₀ := op_zero h
  have h₁ := op_one h
  have h₂ := op_coeff h 0
  have h₃ := op_coeff h 1
  norm_num [coeff_one,coeff_eq_zero_of_natDegree_lt (show F.natDegree < 3 by omega)] at h₀ h₁ h₂ h₃
  have hf : F.coeff 2 ≠ 0 := by
    intro ht
    have ha : F.coeff 1 = 0 := by
      apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
      linear_combination -h₃+4*u*ht
    have hb : F.coeff 0 = 0 := by
      apply mul_left_cancel₀ (show (6:K) ≠ 0 by norm_num)
      linear_combination -h₂+u*ha+8*v*ht
    simp [hb] at h₀
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:K) ≠ 0 by norm_num) hu) hf)
  linear_combination -9*h₁ + 3*u*h₂ - (15*v-u^2)*h₃

theorem linear_relation (h : op 3 1 5 u v F=G) (hg : G.natDegree ≤ 1)
    (hn : G.coeff 0 ≠ 0) :
    u ≠ 0 ∧ (u^2=9*v → u*G.coeff 1=12*G.coeff 0) := by
  have hd : F.natDegree ≤ 3 := op_degree h (by omega) (by
    intro k hk
    exact sub_ne_zero.mpr (by exact_mod_cast (show 3*k+1 ≠ 2*5 by omega)))
  have h₀ := op_zero h
  have h₁ := op_one h
  have h₂ := op_coeff h 0
  have h₃ := op_coeff h 1
  have h₄ := op_coeff h 2
  norm_num [coeff_eq_zero_of_natDegree_lt (show F.natDegree < 4 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 2 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 3 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 4 by omega)] at h₀ h₁ h₂ h₃ h₄
  constructor
  · intro hu
    subst u
    apply hn
    apply mul_left_cancel₀ (show (27:K) ≠ 0 by norm_num)
    linear_combination -27*h₀ - 3*v*h₂ - 7*v^2*h₄
  intro hu
  have hs : u*F.coeff 1=4*v*F.coeff 2 := by
    apply mul_left_cancel₀ (show (6:K) ≠ 0 by norm_num)
    linear_combination -u*h₃ + 2*v*h₄ + 2*F.coeff 2*hu
  have ht : u*F.coeff 1=12*F.coeff 0 := by
    apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
    linear_combination 4*h₂ + 7*hs
  linear_combination -u*h₁+12*h₀-4*F.coeff 0*hu+4*v*ht

theorem quadratic_relation (h : op 1 0 2 u v F=G) (hg : G.natDegree ≤ 2) :
    G.coeff 0=0 ∧ 2*G.coeff 1=u*G.coeff 2 := by
  have hd : F.natDegree ≤ 4 := op_degree h hg (by
    intro k hk
    exact sub_ne_zero.mpr (by exact_mod_cast (show 1*k+0 ≠ 2*2 by omega)))
  have h₀ := op_zero h
  have h₁ := op_one h
  have h₂ := op_coeff h 0
  have h₃ := op_coeff h 1
  have h₄ := op_coeff h 2
  have h₅ := op_coeff h 3
  norm_num [coeff_eq_zero_of_natDegree_lt (show F.natDegree < 5 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 3 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 4 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < 5 by omega)] at h₀ h₁ h₂ h₃ h₄ h₅
  refine ⟨h₀.symm,?_⟩
  apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
  linear_combination -6*h₁+3*u*h₂-(2*v+u^2)*h₃+3*u*v*h₄-6*v^2*h₅

end J2.Split360
