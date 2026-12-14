module

public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # Cubic swapped residue at a simple corner of type 2 to 5 -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {u J v : K}

/-- On the swapped side the cubic residue sees the fourth power of the amplitude. -/
theorem simple25 (h : EndForm 2 5 1 2 A B u (2*J)) (hj : J ≠ 0)
    (hd : R.degree < 5) (hr : R.coeff 4 = v*B.coeff 5) (ht : B ∣ A^3-R) :
    15*v^3*u^4 = J := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 3) rfl
  have hf : f.natDegree ≤ 1 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 2 := by have := t.large.low; omega
  have hz := coeff_eq_zero_of_natDegree_lt (show f.natDegree < 2 by omega)
  have h₁ := t.jet.first_coeff (by decide)
  have h₂ := t.jet.quadratic (by omega) 0 (by decide)
  norm_num [hz] at h₁ h₂
  have hs : g.coeff 2 = 15*f.coeff 1^2/8 := by
    linear_combination h₂/4 + 3*f.coeff 1*h₁/8
  have hh := t.high hf hg rfl rfl
  norm_num [hs] at hh
  rw [eq_div_iff (by simp [t.unit])] at hh
  obtain ⟨l,hl⟩ := jet_exists 1 2 (by decide : 0 < 2) t.jet.base
  have hl₁ := hl.first_coeff (by decide)
  norm_num at hl₁
  have hv := t.swapped_coeff (p := 3) (j := 1) (by decide) (by decide) (by decide)
    (by decide) rfl rfl hd (by simpa using ht) hl
  rw [hr,t.leadB] at hv
  have hw : v = u*f.coeff 1/2 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 t.unit)
    linear_combination -hv+u^6*hl₁/2
  rw [hw]
  linear_combination hh/2

end J2.GD
