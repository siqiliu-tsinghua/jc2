module

public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # The parameter of a 3 to 5 double corner on the order three grid -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R f g l : Polynomial K} {u J v : K}

theorem coeff₃ (h : Jet 5 3 5 f g) (hd : f.natDegree ≤ 2) (hg : g.natDegree ≤ 3) :
    g.coeff 3 = 5*f.coeff 1*(18*f.coeff 2-f.coeff 1^2)/81 ∧
    27*f.coeff 2^2-9*f.coeff 1^2*f.coeff 2+f.coeff 1^4 = 0 := by
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have hz := coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide : 3 < 4))
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hd 0 (by decide)
  have h₃ := h.quadratic hd 1 (by decide)
  have h₄ := h.quadratic hd 2 (by decide)
  norm_num [h₀,hz] at h₁ h₂ h₃ h₄
  have ha : g.coeff 1 = 5*f.coeff 1/3 := by linear_combination h₁/3
  rw [ha] at h₂ h₃
  have hb : g.coeff 2 = 5*(f.coeff 1^2+3*f.coeff 2)/9 := by linear_combination h₂/6
  rw [hb] at h₃ h₄
  have hc : g.coeff 3 = 5*f.coeff 1*(18*f.coeff 2-f.coeff 1^2)/81 := by
    linear_combination h₃/9
  rw [hc] at h₄
  exact ⟨hc,by linear_combination -81*h₄/20⟩

theorem quotient₃ (h : Jet 4 3 4 f l) (hd : f.natDegree ≤ 2) :
    l.coeff 3 = 4*f.coeff 1*(9*f.coeff 2-f.coeff 1^2)/81 := by
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hd 0 (by decide)
  have h₃ := h.quadratic hd 1 (by decide)
  norm_num [h₀] at h₁ h₂ h₃
  have ha : l.coeff 1 = 4*f.coeff 1/3 := by linear_combination h₁/3
  rw [ha] at h₂ h₃
  have hb : l.coeff 2 = 2*(f.coeff 1^2+6*f.coeff 2)/9 := by linear_combination h₂/6
  rw [hb] at h₃
  linear_combination h₃/9

theorem shape (h : Terminal 3 5 2 3 5 A B f g u (3*J)) (hd : R.degree < 10)
    (hr : R.coeff 9 = v*B.coeff 10) (ht : B ∣ A^3-R) :
    ∃ t : K, t^2-3*t+3 = 0 ∧
      J = u^8*f.coeff 1^5*(5*t*(2*t-1)/729) ∧
      v = u^4*f.coeff 1^3*(4*(t-1)/81) := by
  have hf : f.natDegree ≤ 2 := by have := h.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := h.large.low; omega
  obtain ⟨a,ha,he⟩ := h.bracket
  have hn := quadratic_source ha h.rp h.small.base h.large.base (by omega) he hf (by decide)
  obtain ⟨h₃,h₄⟩ := coeff₃ h.jet hf hg
  obtain ⟨l,hl⟩ := jet_exists (f := f) 4 4 (by decide : 0 < 3) h.jet.base
  have hv := h.swapped_coeff (p := 3) (j := 1) (by decide) (by decide) (by decide)
    (by decide) rfl rfl hd (by simpa using ht) hl
  have hh := h.high hf hg rfl rfl
  norm_num [h₃] at hh
  rw [eq_div_iff (by simp [h.unit])] at hh
  rw [hr,h.leadB,quotient₃ hl hf] at hv
  refine ⟨9*f.coeff 2/f.coeff 1^2,?_,?_,?_⟩
  · field_simp
    linear_combination 3*h₄
  · field_simp
    linear_combination -243*hh
  apply mul_left_cancel₀ (pow_ne_zero 5 h.unit)
  field_simp
  linear_combination -81*hv

end J2.GD.Double35
