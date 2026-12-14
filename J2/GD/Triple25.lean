module

public import J2.GD.TerminalValue
public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # A triple corner of type 2 to 5 on the five-step grid -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u J v : K}

/-- The source fixes the square of the first residue up to the leading amplitude. -/
theorem triple25 (h : EndForm 2 5 3 5 A B u (5*J)) (hj : J ≠ 0)
    (hd : R.degree < 6) (hr : R.coeff 5 = v*A.coeff 6) (ht : A ∣ B-R) :
    20*u*v^2 = -9*J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 4) rfl
  have hf : f.natDegree ≤ 1 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := t.large.low; omega
  have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 2 by omega)
  have ha : f.natDegree ≤ 2 := by omega
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.quadratic ha 0 (by decide)
  have h₃ := t.jet.quadratic ha 1 (by decide)
  norm_num [hz] at h₁ h₂ h₃
  have hs : g.coeff 3 = 5*f.coeff 1^3/16 := by
    linear_combination h₃/6 + f.coeff 1*h₂/24 + f.coeff 1^2*h₁/16
  have hh := t.high hf hg rfl rfl
  norm_num [hs] at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  obtain ⟨l,hl⟩ := jet_exists 3 3 (by decide : 0 < 2) t.jet.base
  have hl₁ := hl.first_coeff (by decide)
  have hl₂ := hl.quadratic ha 0 (by decide)
  norm_num [hz] at hl₁ hl₂
  have he : l.coeff 2 = 3*f.coeff 1^2/8 := by
    linear_combination hl₂/4 + f.coeff 1*hl₁/8
  have hv := t.coefficient (j := 1) (p := 1) (w := 0) (d := 2) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  rw [he,pow_one,pow_one] at hv
  have hw : v = 3*u^3*f.coeff 1^2/8 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 t.unit)
    linear_combination -hv
  rw [hw]
  linear_combination -9*hh/5

end J2.GD
