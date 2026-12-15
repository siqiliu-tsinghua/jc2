module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # The first GD coefficient at the 8:11 triple root -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K]
    {A B f g l R : Polynomial K} {u J : K}

open GD

abbrev Triple (A B f g : Polynomial K) (u J : K) :=
  Terminal 8 11 3 8 7 A B f g u J

theorem triple_first (h : Triple A B f g u J) : f.coeff 1 ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h.bracket
  have hd := theta_le 11 8 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hd
  have df : f.natDegree = 3 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree = 4 := by have := h.small.low; have := h.large.low; omega
  have hf : f.coeff 3 ≠ 0 := by
    rw [← df,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at df)
  have hg : g.coeff 4 ≠ 0 := by
    rw [← dg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at dg)
  have hf' (j : ℕ) (hj : 3 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' : g.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  intro h₁
  have h₂ := h.jet.recurrence 2 (by decide)
  have h₃ := h.jet.recurrence 3 (by decide)
  have h₄ := h.jet.recurrence 4 (by decide)
  have h₅ := h.jet.recurrence 5 (by decide)
  have hz := h.jet.first_coeff (by decide)
  have h₀ := h.large.base
  norm_num [h₁] at hz
  norm_num [Finset.sum_range_succ,hg',hf',hz,h₀,h₁] at h₂ h₃ h₄ h₅
  have hv : f.coeff 2*f.coeff 3 = 0 := by
    linear_combination (51*f.coeff 3*h₂ - 4*f.coeff 2*h₃ + 48*h₅) / (-990)
  have hu := (mul_eq_zero.mp hv).resolve_right hf
  rw [hu] at h₄
  apply hg
  linear_combination h₄/32

theorem rational_nonzero (h : Triple A B f g u J) (hd : R.degree < 192)
    (hr : R.coeff 191 = 0) (hv : A^8 ∣ X*B^6-R) : False := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 2 2 (by decide : 0 < 8) h.jet.base
  have he := h.missing (w := 1) (p := 6) (j := 8) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using hv) hl
  have hh := hl.first_coeff (by decide)
  apply triple_first h
  rw [he] at hh
  norm_num at hh
  exact hh

end J2.TwoSeventyThree
