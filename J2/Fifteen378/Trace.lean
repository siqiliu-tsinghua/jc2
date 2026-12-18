module

public import J2.Fifteen378.Squares
public import J2.ClockReduction.Sites

/-! # No choice of square roots of the five inverse weights has zero sum -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K]

open ClockReduction
open scoped Classical

private theorem trace_poly {s : Finset K} (hs : s.card = 5) {W : K → K}
    (hw : ∑ i ∈ s, W i = 0) :
    ∃ b c d e : K, ∀ i ∈ s, W i^5+b*W i^3+c*W i^2+d*W i+e = 0 := by
  let F := sites s W
  have hd : F.natDegree = 5 := (sites_degree _ _).trans hs
  have hm : F.coeff 5 = 1 := by rw [← hd,coeff_natDegree,(sites_monic s W).leadingCoeff]
  have hn : F.coeff 4 = 0 := by
    have he := prod_X_sub_C_coeff_card_pred s W (by omega)
    rw [hs,hw,neg_zero] at he
    exact he
  refine ⟨F.coeff 3,F.coeff 2,F.coeff 1,F.coeff 0,fun i hi => ?_⟩
  have hv : F.eval (W i) = 0 := sites_eval W hi
  conv_lhs at hv => rw [F.as_sum_range_C_mul_X_pow,hd]
  norm_num [Finset.sum_range_succ,hn,hm] at hv
  linear_combination hv

/-- Eliminating the sign from the trace polynomial and subtracting the quintic
leaves a quartic. Five distinct squared values would force it to vanish. -/
private def difference (b c d e : K) : K[X] :=
  C (2*b+144)*X^4 + C (b^2+2*d-5328)*X^3 + C (2*b*d-c^2+56448)*X^2 +
    C (d^2-2*c*e+216000)*X^1 + C (221184-e^2)*X^0

private theorem difference_degree (b c d e : K) : (difference b c d e).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [difference,coeff_add,coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

private theorem difference_eval {b c d e x : K}
    (h : x^5+b*x^3+c*x^2+d*x+e = 0) (h' : squareModel (x^2) = 0) :
    (difference b c d e).eval (x^2) = 0 := by
  simp only [difference,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  unfold squareModel at h'
  linear_combination (x^5+b*x^3-c*x^2+d*x-e)*h-h'

variable [CharZero K]

private theorem difference_ne (b c d e : K) : difference b c d e ≠ 0 := by
  intro h
  have h₄ := congrArg (fun p => coeff p 4) h
  have h₃ := congrArg (fun p => coeff p 3) h
  have h₂ := congrArg (fun p => coeff p 2) h
  have h₁ := congrArg (fun p => coeff p 1) h
  have h₀ := congrArg (fun p => coeff p 0) h
  simp only [difference,coeff_add,coeff_C_mul_X_pow,coeff_zero] at h₀ h₁ h₂ h₃ h₄
  norm_num at h₀ h₁ h₂ h₃ h₄
  have hb : b = -72 := by linear_combination h₄/2
  rw [hb] at h₃ h₂
  have hd : d = 72 := by linear_combination h₃/2
  rw [hd] at h₂ h₁
  apply (by norm_num : (2038431744:K) ≠ 0)
  linear_combination (110592+c*e)*h₁/2-e^2*h₂-46080*h₀

theorem trace_obstruction {s : Finset K} (hs : s.card = 5) {W : K → K}
    (hw : ∑ i ∈ s, W i = 0) (he : ∀ i ∈ s, squareModel (W i^2) = 0)
    (hi : ∀ i ∈ s, ∀ j ∈ s, W i^2 = W j^2 → i = j) : False := by
  obtain ⟨b,c,d,e,hf⟩ := trace_poly hs hw
  apply difference_ne b c d e
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun i : ↥s => W i^2)
    (fun i j h => Subtype.ext (hi _ i.property _ j.property h))
  · intro i
    exact difference_eval (hf _ i.property) (he _ i.property)
  rw [Fintype.card_coe,hs]
  exact (difference_degree ..).trans_lt (by decide)

end J2.Fifteen378
