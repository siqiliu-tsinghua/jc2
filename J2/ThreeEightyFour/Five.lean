module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # The third and first moments of the quadratic at (160,384) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Five
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B f g l R : Polynomial K} {u J : K}

/-- If the third coefficient of f^(7/5) vanished, the first two coefficients
of f would be in the ratio b = a²/10. -/
theorem third_zero (h : Jet 7 5 4 f l) (hd : f.natDegree ≤ 2)
    (hn : f.coeff 1 ≠ 0) (hz : l.coeff 3 = 0) :
    f.coeff 2 = f.coeff 1^2/10 := by
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hd 0 (by decide)
  have h₃ := h.quadratic hd 1 (by decide)
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  norm_num [h₀,hz] at h₁ h₂ h₃
  have a : l.coeff 1 = 7*f.coeff 1/5 := by linear_combination h₁/5
  rw [a] at h₂ h₃
  have b : l.coeff 2 = 7*(f.coeff 1^2+5*f.coeff 2)/25 := by linear_combination h₂/10
  rw [b] at h₃
  apply mul_left_cancel₀ hn
  linear_combination -5*h₃/42

theorem sixth_nonzero (h : Jet 12 5 7 f g) (hd : f.natDegree ≤ 2)
    (hn : f.coeff 1 ≠ 0) (hb : f.coeff 2 = f.coeff 1^2/10) : g.coeff 6 ≠ 0 := by
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hd 0 (by decide)
  have h₃ := h.quadratic hd 1 (by decide)
  have h₄ := h.quadratic hd 2 (by decide)
  have h₅ := h.quadratic hd 3 (by decide)
  have h₆ := h.quadratic hd 4 (by decide)
  norm_num [hb,h₀] at h₁ h₂ h₃ h₄ h₅ h₆
  have a : g.coeff 1 = 12*f.coeff 1/5 := by linear_combination h₁/5
  rw [a] at h₂ h₃
  have b : g.coeff 2 = 48*f.coeff 1^2/25 := by linear_combination h₂/10
  rw [b] at h₃ h₄
  have c : g.coeff 3 = 14*f.coeff 1^3/25 := by linear_combination h₃/15
  rw [c] at h₄ h₅
  have d : g.coeff 4 = 63*f.coeff 1^4/1250 := by linear_combination h₄/20
  rw [d] at h₅ h₆
  have e : g.coeff 5 = 63*f.coeff 1^5/15625 := by linear_combination h₅/25
  rw [e] at h₆
  intro hz
  rw [hz] at h₆
  apply pow_ne_zero 6 hn
  linear_combination (15625/504)*h₆

abbrev Angle (A B f g : Polynomial K) (u J : K) := Terminal 5 12 5 12 7 A B f g u J

theorem five_linear (h : Angle A B f g u J) : f.coeff 1 ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h.bracket
  exact quadratic_source ha h.rp h.small.base h.large.base
    (by have := h.large.low; omega) he (by have := h.small.low; omega) (by decide)

theorem plain_five (h : Angle A B f g u J) (hd : R.degree < 25)
    (hr : R.coeff 24 = 0) (hdiv : A ∣ B-R) : False := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 7 4 (by decide : 0 < 5) h.jet.base
  have hz := h.missing (w := 0) (p := 1) (j := 1) (d := 3) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using hdiv) hl
  have hf : f.natDegree ≤ 2 := by have := h.small.low; omega
  have hn := five_linear h
  exact sixth_nonzero h.jet hf hn (third_zero hl hf hn hz)
    (coeff_eq_zero_of_natDegree_lt (by have := h.large.low; omega))

theorem weighted_five (h : Angle A B f g u J) (hd : R.degree < 50)
    (hr : R.coeff 49 = 0) (hdiv : A^2 ∣ X*B-R) : False := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 2 2 (by decide : 0 < 5) h.jet.base
  have hz := h.missing (w := 1) (p := 1) (j := 2) (d := 1) (by decide) (by decide)
    (by decide) rfl rfl hd hr (by simpa using hdiv) hl
  have hx := hl.first_coeff (by decide)
  exact five_linear h (by simpa [hz] using hx)

end J2.ThreeEightyFour.Five
