module

public import J2.GD.TerminalValue
public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # Simple terminal points of type 3 to 4 on the two-step grid -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u J v : K}

/-- The leading residue v satisfies 12 v³ u⁴ = −J, with u the actual
derivative of the common polynomial at the simple root. -/
theorem simple34 (h : EndForm 3 4 1 2 A B u (2*J)) (hj : J ≠ 0)
    (hd : R.degree < 3) (hr : R.coeff 2 = v*A.coeff 3) (ht : A ∣ B-R) :
    12*v^3*u^4 = -J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 3) rfl
  have hf : f.natDegree ≤ 1 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 2 := by have := t.large.low; omega
  have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 2 by omega)
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.quadratic (by omega) 0 (by decide)
  norm_num [hz] at h₁ h₂
  have hs : g.coeff 2 = 2*f.coeff 1^2/9 := by
    linear_combination h₂/6+f.coeff 1*h₁/18
  have hh := t.high hf hg rfl rfl
  norm_num [hs] at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  obtain ⟨l,hl⟩ := jet_exists 1 2 (by decide : 0 < 3) t.jet.base
  have hl₁ := hl.first_coeff (by decide)
  norm_num at hl₁
  have hv := t.coefficient (j := 1) (p := 1) (w := 0) (d := 1) (v := v)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  have hw : v = u*f.coeff 1/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 t.unit)
    linear_combination -hv+u^4*hl₁/3
  rw [hw]
  linear_combination -hh/2

end J2.GD
