module

public import J2.FivePair.Code

/-! # Normalization by the second coefficient of the fourth root -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Check

variable {K : Type*} [Field K] {a b c d e u v w t J L : K}
    {A B f g l s : K[X]}


structure Normalized (f : K[X]) (a c d e t : K) : Prop where
  tn : t ≠ 0
  en : e ≠ 0
  low : f.natDegree ≤ 5
  one : f.coeff 1 = 4*a*t
  two : f.coeff 2 = (6*a^2+1)*t^2
  three : f.coeff 3 = (4*a^3+2*a+c)*t^3
  four : f.coeff 4 = (a^4+a^2+a*c+d)*t^4
  five : f.coeff 5 = e*t^5

variable [CharZero K]

theorem normalize [IsAlgClosed K] (h : TwoEighty.Five A B f g u L) :
    ∃ a c d e t, Normalized f a c d e t := by
  obtain ⟨v,hv,he⟩ := h.bracket
  have hh := theta_le 5 4 f g
  rw [he,natDegree_C_mul hv,natDegree_X_pow] at hh
  have df : f.natDegree = 5 := by have := h.small.low; have := h.large.low; omega
  have hm : f.coeff 5 ≠ 0 := by
    rw [← df,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro he; simp [he] at df)
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 3 (by decide : 0 < 4) h.jet.base
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (4*l.coeff 2) (by decide : 0 < 2)
  have hn : t ≠ 0 := by
    intro hz
    exact (mul_ne_zero (by norm_num : (4:K) ≠ 0) (TwoEighty.square_coeff h hl))
      (by rw [← ht,hz]; ring)
  let a := l.coeff 1/t
  let c := f.coeff 3/t^3-(4*a^3+2*a)
  refine ⟨a,c,f.coeff 4/t^4-(a^4+a^2+a*c),f.coeff 5/t^5,t,hn,
    div_ne_zero hm (pow_ne_zero _ hn),df.le,?_,?_,?_,?_,?_⟩
  · have h₁ := hl.first_coeff (by decide)
    norm_num at h₁
    unfold a
    field_simp
    linear_combination -h₁
  · have h₁ := hl.first_coeff (by decide)
    have h₂ := hl.recurrence 2 (by decide)
    have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
    norm_num [Finset.sum_range_succ,h₀] at h₁ h₂
    rw [add_mul,mul_assoc,← mul_pow,show a*t = l.coeff 1 from div_mul_cancel₀ _ hn,ht]
    linear_combination -h₂/2 - l.coeff 1*h₁*3/2
  · unfold c
    field_simp
    ring
  · field_simp
    ring
  · field_simp

namespace Normalized

omit [CharZero K] in
theorem high (h : Normalized f a c d e t) (j : ℕ) (hj : 5 < j) : f.coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.low.trans_lt hj)

theorem fourth (h : Normalized f a c d e t) (hl : Jet 1 4 3 f l) :
    l.coeff 1 = a*t ∧ l.coeff 2 = t^2/4 := by
  have h₁ := hl.first_coeff (by decide)
  norm_num [h.one] at h₁
  have he : l.coeff 1 = a*t := by linear_combination h₁/4
  have h₂ := hl.recurrence 2 (by decide)
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  norm_num [Finset.sum_range_succ,h₀,h.one,h.two,he] at h₂
  exact ⟨he,by linear_combination h₂/8⟩

theorem half (h : Normalized f a c d e t) (hl : Jet 2 4 4 f l) :
    l.coeff 1 = 2*a*t ∧ l.coeff 2 = (a^2+1/2)*t^2 ∧ l.coeff 3 = c*t^3/2 := by
  have h₁ := hl.first_coeff (by decide)
  norm_num [h.one] at h₁
  have he : l.coeff 1 = 2*a*t := by linear_combination h₁/4
  have h₂ := hl.recurrence 2 (by decide)
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  norm_num [Finset.sum_range_succ,h₀,h.one,h.two,he] at h₂
  have hu : l.coeff 2 = (a^2+1/2)*t^2 := by linear_combination h₂/8
  have h₃ := hl.recurrence 3 (by decide)
  norm_num [Finset.sum_range_succ,h₀,h.one,h.two,h.three,he,hu] at h₃
  exact ⟨he,hu,by linear_combination h₃/12⟩

end Normalized

end J2.FivePair
