module

public import J2.Orbit360.Profile
public import J2.TwoHundred.Scalars

/-! # The terminal coefficients of the mixed octic -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q E G U L A : Plane K} {F f D : K[X]}
    {J γ δ ρ η a b c s z : K} {u : Finset K} {v : K → K}
    {i j k l m n p q r : ℕ}
open ClockReduction
open scoped Classical

variable [CharZero K]

def Top (E G : Plane K) := TwoHundred.Scalars
  (entry E 0 1) (entry E 0 2) (entry E 0 3) (entry E 0 4)
  (entry G 0 1) (entry G 0 2) (entry G 0 3) (entry G 0 4) (entry G 0 5)

set_option maxHeartbeats 1200000 in
theorem Core.top (h : Core E G U L A J) (hJ : J ≠ 0)
    (h₁ : entry E 0 0 = 1) (h₂ : entry G 0 0 = 1) :
    Top E G ∧ J = 2*entry E 0 4*entry G 0 5 := by
  have le₅ (n : ℕ) (hn : 12+0 < 3*n) := h.left 0 n hn
  have ri₆ (n : ℕ) (hn : 16+0 < 3*n) := h.right 0 n hn
  have hj : J = 2*entry E 0 4*entry G 0 5 := by
    have hx := h.jac 0 9
    norm_num [bracket,Finset.sum_range_succ,le₅,ri₆] at hx
    linear_combination -hx
  refine ⟨?_,hj⟩
  constructor
  · have hx := h.jac 0 1
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 2
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 3
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 4
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂] at hx
    linear_combination hx/2
  · have hx := h.jac 0 5
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅] at hx
    linear_combination hx/2
  · have hx := h.jac 0 6
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/2
  · have hx := h.jac 0 7
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/14
  · have hx := h.jac 0 8
    norm_num [bracket,Finset.sum_range_succ,h₁,h₂,le₅,ri₆] at hx
    linear_combination hx/2
  intro hz
  rw [mul_assoc,hz,mul_zero] at hj
  exact hJ hj

theorem Profile.top (h : Profile E G U L A J F D) (hJ : J ≠ 0) (hf : F.coeff 0 = 1) :
    Top E G ∧ J = 2*entry E 0 4*entry G 0 5 := by
  apply h.toCore.top hJ
  · rw [h.firstColumn,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]
  rw [h.secondColumn,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,hf,one_pow]

end J2.Orbit360
