module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # A nonzero second coefficient of the fourth root at slope 11/4 -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B f g l R : Polynomial K}
    {u J a b c d : K}

abbrev Five (A B f g : Polynomial K) (u J : K) :=
  GD.Terminal 4 5 5 4 11 A B f g u J

theorem tail (hd : d ≠ 0)
    (h₇ : b*(3*a*b-2*c) = 0)
    (h₈ : 21*a^2*b^2+2*a*b*c-16*b*d-8*c^2 = 0)
    (h₉ : 4*a^3*b^2+b^3-8*c*d = 0)
    (h₁₀ : a^4*b^2-2*a*c*d+b^2*c-10*d^2 = 0) : False := by
  have hb : b ≠ 0 := by
    rintro rfl
    have hc : c = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -h₈/8)
    rw [hc] at h₁₀
    exact hd (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination -h₁₀/10))
  have hc : c = 3*a*b/2 := by linear_combination -((mul_eq_zero.mp h₇).resolve_left hb)/2
  subst c
  have he : d = 3*a^2*b/8 := by
    apply mul_left_cancel₀ hb
    linear_combination -h₈/16
  subst d
  have ha : a^4*b^2 = 0 := by
    linear_combination -32*(h₁₀-3*a*h₉/2)/25
  apply hd
  rw [(pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    ((mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hb))]
  ring

set_option maxHeartbeats 1400000 in
theorem square_coeff (h : Five A B f g u J) (hl : Jet 1 4 3 f l) : l.coeff 2 ≠ 0 := by
  obtain ⟨s,hs,he⟩ := h.bracket
  have hh := theta_le 5 4 f g
  rw [he,natDegree_C_mul hs,natDegree_X_pow] at hh
  have df : f.natDegree = 5 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree ≤ 6 := by have := h.large.low; omega
  intro hl₂
  let a := l.coeff 1
  let b := f.coeff 3-4*a^3
  let c := f.coeff 4-a^4
  let d := f.coeff 5
  have hd : d ≠ 0 := by
    unfold d
    rw [← df,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at df)
  have f₁ : f.coeff 1 = 4*a := by
    simpa [a,eq_comm] using hl.first_coeff (by decide)
  have f₂ : f.coeff 2 = 6*a^2 := by
    have h₂ := hl.recurrence 2 (by decide)
    have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
    norm_num [Finset.sum_range_succ,h₀,hl₂,f₁,show l.coeff 1 = a from rfl] at h₂
    linear_combination -h₂/2
  have f₃ : f.coeff 3 = 4*a^3+b := by unfold b; ring
  have f₄ : f.coeff 4 = a^4+c := by unfold c; ring
  have f₅ : f.coeff 5 = d := rfl
  have hf (j : ℕ) (hj : 5 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg (j : ℕ) (hj : 6 < j) : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g₀ := h.large.base
  have g₁ : g.coeff 1 = 5*a := by
    have ht := h.jet.recurrence 1 (by decide)
    norm_num [Finset.sum_range_succ,f₁,g₀] at ht
    linear_combination ht/4
  have g₂ : g.coeff 2 = 10*a^2 := by
    have ht := h.jet.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,g₀,g₁] at ht
    linear_combination ht/8
  have g₃ : g.coeff 3 = 10*a^3+5*b/4 := by
    have ht := h.jet.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,g₀,g₁,g₂] at ht
    linear_combination ht/12
  have g₄ : g.coeff 4 = 5*a^4+5*(a*b+c)/4 := by
    have ht := h.jet.recurrence 4 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,g₀,g₁,g₂,g₃] at ht
    linear_combination ht/16
  have g₅ : g.coeff 5 = a^5+5*(a*c+d)/4 := by
    have ht := h.jet.recurrence 5 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄] at ht
    linear_combination ht/20
  have g₆ : g.coeff 6 = 5*a*d/4+5*b^2/32 := by
    have ht := h.jet.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄,g₅,hf] at ht
    linear_combination ht/24
  apply tail (a := a) (b := b) (c := c) hd
  · have ht := h.jet.recurrence 7 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄,g₅,g₆,hf,hg] at ht
    linear_combination 8*ht/35
  · have ht := h.jet.recurrence 8 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄,g₅,g₆,hf,hg] at ht
    linear_combination 8*ht/5
  · have ht := h.jet.recurrence 9 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄,g₅,g₆,hf,hg] at ht
    linear_combination 32*ht/45
  · have ht := h.jet.recurrence 10 (by decide)
    norm_num [Finset.sum_range_succ,f₁,f₂,f₃,f₄,f₅,g₀,g₁,g₂,g₃,g₄,g₅,g₆,hf,hg] at ht
    linear_combination 8*ht/5

theorem second_nonzero (h : Five A B f g u J) (ha : a ≠ 0) (hd : R.degree < 20)
    (hr : R.coeff 19 = 0) (hv : A ∣ C a*X^2*B-R) : False := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 3 (by decide : 0 < 4) h.jet.base
  apply square_coeff h hl
  apply h.missing (R := C a⁻¹*R) (w := 2) (p := 1) (j := 1) (d := 2)
    (by decide) (by decide) (by decide) rfl rfl _ _ _ hl
  · rwa [degree_C_mul (inv_ne_zero ha)]
  · rw [coeff_C_mul,show 1*(4*5)-1 = 19 from rfl,hr,mul_zero]
  · have he := dvd_mul_of_dvd_right hv (C a⁻¹)
    rw [pow_one,pow_one]
    rwa [mul_sub,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at he

end J2.TwoEighty
