module

public import J2.Octuple.Rows
public import J2.Minors.Reflect

/-! # Nonsingularity of the terminal four by four block -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Eightfold.Angle

variable {K : Type*} [Field K] {A B R : K[X]} {a b t d e u L c v : K}

def three (x y z : K) (j : ℕ) : K :=
  if j = 0 then x else if j = 3 then y else if j = 6 then z else 0

def four (μ : ℕ → K) : Matrix (Fin 4) (Fin 4) K :=
  .of fun r s => μ (r.val+s.val)

theorem minor (x y z : K) : (four (three x y z)).det = -y^2*(x*z-y^2) := by
  rw [four,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.of_apply]
  norm_num [three,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

structure Quartet (A B : K[X]) (c : K) (μ : ℕ → K) : Prop where
  nz : (four μ).det ≠ 0
  read : ∀ j ≤ 6, ∀ v, (¬ 3 ∣ j → v = 0) → Trace A B c j v → v = μ j

theorem quartet [CharZero K] (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0)
    (hn : L ≠ 0) (hc : c ≠ 0) : ∃ μ, Quartet A B c μ := by
  obtain ⟨a,b,t,d,e,ha⟩ := representation h hu
  obtain ⟨g,s⟩ := rows h hu ha
  refine ⟨three (c*u*t) (c*u*d) (c*u*(e-a*d)),?_,?_⟩
  · rw [minor,show c*u*t*(c*u*(e-a*d))-(c*u*d)^2 =
        (c*u)^2*(t*(e-a*d)-d^2) by ring]
    have w := mul_ne_zero hc hu
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero w (s.nonzero hn).2)))
      (mul_ne_zero (pow_ne_zero _ w) (separated s hn))
  intro j hj v hv hr
  by_cases h₀ : j = 0 ∨ j = 3 ∨ j = 6
  · rcases h₀ with rfl|rfl|rfl
    · exact trace0 h hu ha g hr
    · exact trace3 h hu ha g hr
    exact trace6 h hu ha g hr
  rw [hv (by omega)]
  simp (disch := omega) only [three,ite_eq_right]

end J2.Octuple
