module

public import J2.Eleven372.Short

/-! # Reading the quintic and its two endpoint values -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

namespace Mother
omit [CharZero K] [IsAlgClosed K] in
theorem eval_five (hg : G.natDegree ≤ 5) (hm : G.coeff 5 = 1) :
    G.eval 1 = 1^5+G.coeff 4*1^4+G.coeff 3*1^3+G.coeff 2*1^2+G.coeff 1*1+G.coeff 0 := by
  have hs := le_natDegree_of_ne_zero (hm.trans_ne one_ne_zero)
  have ht := G.as_sum_range_C_mul_X_pow
  rw [le_antisymm hg hs] at ht
  conv_lhs => rw [ht]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,eval_add,eval_zero,eval_mul,eval_C,
    eval_pow,eval_X,hm]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem endpoints (he : operator (base K) (light a (a*t)) G = 21*excess t+C b) :
    19*a*((t+1)*G.eval 1+t*G.coeff 0) = 21*((t+1)^7+t^7) := by
  have h₀ := congrArg (eval 0) he
  have h₁ := congrArg (eval 1) he
  simp only [operator,base,light,excess,derivative_sub,derivative_add,derivative_mul,
    derivative_pow,derivative_C,derivative_X,eval_sub,eval_add,eval_mul,eval_pow,eval_C,
    eval_X,eval_ofNat,eval_one,eval_zero] at h₀ h₁
  rw [coeff_zero_eq_eval_zero]
  norm_num at h₀ h₁
  linear_combination h₁-h₀

omit [IsAlgClosed K] in
theorem read (hd : G.natDegree ≤ 5)
    (he : operator (base K) (light a (a*t)) G = 21*excess t+C b) :
    Rows 1 a t (G.coeff 0) (G.coeff 1) (G.coeff 2) (G.coeff 3) (G.coeff 4) := by
  have h₆ := coeff_eq_zero_of_natDegree_lt (show G.natDegree < 6 by omega)
  have h₇ := coeff_eq_zero_of_natDegree_lt (show G.natDegree < 7 by omega)
  have h₈ := coeff_eq_zero_of_natDegree_lt (show G.natDegree < 8 by omega)
  have hh := endpoints he
  rw [operator_terms] at he
  have h8 := congrArg (fun D => coeff D 8) he
  simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
    excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at h8
  norm_num [h₆,h₇,h₈] at h8
  have hm : G.coeff 5 = 1 := by linear_combination h8/21
  rw [eval_five hd hm] at hh
  constructor
  · have H := congrArg (fun D => coeff D 7) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num [h₆,h₇,hm] at H
    linear_combination H
  · have H := congrArg (fun D => coeff D 6) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num [h₆,hm] at H
    linear_combination H
  · have H := congrArg (fun D => coeff D 5) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num [hm] at H
    linear_combination H
  · have H := congrArg (fun D => coeff D 4) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num at H
    linear_combination H
  · have H := congrArg (fun D => coeff D 3) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num at H
    linear_combination H
  · have H := congrArg (fun D => coeff D 2) he
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
      excess,coeff_X_pow,coeff_X_mul,coeff_X,GD.radial_coeff] at H
    norm_num at H
    linear_combination H
  exact hh

theorem collect (h : Pair P Q R f J a b) :
    ∃ t u v w y z, b = a*t ∧ Rows 1 a t u v w y z := by
  obtain ⟨G,hd,he⟩ := h.reduced
  obtain ⟨D,c,hD,hc⟩ := short_clock hd he
  have ha := nonsymmetric h.nz hD hc
  let t := b/a
  have ht : b = a*t := (mul_div_cancel₀ _ ha).symm
  rw [ht] at hc
  obtain ⟨U,q,hU,hq⟩ := short ha hD hc
  exact ⟨_,_,_,_,_,_,ht,read hU hq⟩

end Mother

end J2.Eleven372
