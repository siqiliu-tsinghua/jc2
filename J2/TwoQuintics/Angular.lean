module

public import J2.TwoQuintics.Compare
public import J2.GD.TerminalValue
public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # Cubic equation for the amplitude of a fivefold angle of type 3 to 7 -/

@[expose] public section
noncomputable section
namespace J2.TwoQuintics
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g A B R : K[X]} {u J v : K}

theorem normalized (h : Jet 7 3 7 f g) (hf : f.natDegree ≤ 2)
    (hg : g.natDegree ≤ 5) (hn : f.coeff 1 ≠ 0) :
    ∃ x : K, angle x = 0 ∧ 2187*f.coeff 2*g.coeff 5 = 7*f.coeff 1^7*x := by
  let a := f.coeff 1
  let w := f.coeff 2/a^2
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ : f.coeff 2 = w*a^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hn)).symm
  have s₁ := h.first_coeff (by decide)
  have s₂ := h.quadratic hf 0 (by decide)
  have s₃ := h.quadratic hf 1 (by decide)
  have s₄ := h.quadratic hf 2 (by decide)
  have s₅ := h.quadratic hf 3 (by decide)
  have s₆ := h.quadratic hf 4 (by decide)
  have h₆ : g.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [h₀,h₁,h₆,show f.coeff 1 = a from rfl] at s₁ s₂ s₃ s₄ s₅ s₆
  have g1 : g.coeff 1 = 7*a/3 := by linear_combination s₁/3
  rw [g1] at s₂ s₃
  have g2 : g.coeff 2 = 7*(3*w+2)*a^2/9 := by linear_combination s₂/6
  rw [g2] at s₃ s₄
  have g3 : g.coeff 3 = 14*(18*w+1)*a^3/81 := by linear_combination s₃/9
  rw [g3] at s₄ s₅
  have g4 : g.coeff 4 = 7*(54*w^2+18*w-1)*a^4/243 := by linear_combination s₄/12
  rw [g4] at s₅ s₆
  have g5 : g.coeff 5 = 7*(54*w^2-12*w+1)*a^5/729 := by linear_combination s₅/15
  rw [g5] at s₆
  have hw : 162*w^3-162*w^2+45*w-4 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 (show a ≠ 0 from hn))
    linear_combination -729*s₆/14
  refine ⟨126*w^2-42*w+4,?_,?_⟩
  · unfold angle
    linear_combination 686*(162*w^3-9*w+1)*hw
  rw [h₁,g5]
  change _ = 7*a^7*_
  linear_combination 7*a^7*hw

theorem angular (h : EndForm 3 7 5 7 A B u (7*J)) (hj : J ≠ 0)
    (hd : R.degree < 30) (hr : R.coeff 29 = v*(A^2).coeff 30)
    (hv : A^2 ∣ X*B-R) : ∃ x : K, angle x = 0 ∧ 7*u^3*v^7*x = -J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 7) rfl
  have hf : f.natDegree ≤ 2 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 5 := by have := t.large.low; omega
  obtain ⟨c,hc,hc'⟩ := t.bracket
  have hn := quadratic_source hc (by decide) t.small.base t.large.base (by omega) hc' hf (by decide)
  obtain ⟨x,hx,hx'⟩ := normalized t.jet hf hg hn
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 2 (by decide : 0 < 3) t.jet.base
  have ht := t.coefficient (v := v) (p := 1) (j := 2) (w := 1) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using hv) hl
  have h₁ := hl.first_coeff (by decide)
  norm_num at ht h₁
  have he : v = u*f.coeff 1/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 t.unit)
    linear_combination -ht + u^7*h₁/3
  have hh := t.high hf hg rfl rfl
  norm_num at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  refine ⟨x,hx,?_⟩
  rw [he]
  linear_combination -hh/7 - u^10*hx'/2187

end J2.TwoQuintics
