module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # First fractional coefficient of a 4:5 terminal quadruple -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R f g : Polynomial K} {u L : K}

theorem Terminal.four_first (h : Terminal 4 5 4 5 7 A B f g u L) : f.coeff 1 ≠ 0 := by
  have ha := h.small.low
  have hb := h.large.low
  obtain ⟨t,ht,he⟩ := h.bracket
  have hd := theta_le 5 4 f g
  rw [he,natDegree_C_mul ht,natDegree_X_pow] at hd
  have hf : f.natDegree = 3 := by omega
  have hg : g.natDegree = 4 := by omega
  have hn : f.coeff 3 ≠ 0 := by
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hf)
  have hm : g.coeff 4 ≠ 0 := by
    rw [← hg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro hz; simp [hz] at hg)
  intro h₀
  have h₁ : g.coeff 1 = 0 := by
    have hv := h.jet.first_coeff (by decide)
    norm_num [h₀] at hv
    exact hv
  have u₀ := h.large.base
  have h₂ := h.jet.recurrence 2 (by decide)
  have h₃ := h.jet.recurrence 3 (by decide)
  have h₄ := h.jet.recurrence 4 (by decide)
  have h₅ := h.jet.recurrence 5 (by decide)
  have h₆ := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 3 < 4))
  have h₇ := coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by decide : 3 < 5))
  have h₈ := coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by decide : 4 < 5))
  norm_num [Finset.sum_range_succ,h₀,h₁,u₀,h₆,h₇,h₈] at h₂ h₃ h₄ h₅
  have hc : f.coeff 2*f.coeff 3 = 0 := by
    linear_combination -4*h₅/25 - 7*f.coeff 3*h₂/50 + 2*f.coeff 2*h₃/75
  have hv := (mul_eq_zero.mp hc).resolve_right hn
  apply hm
  rw [hv] at h₄
  linear_combination h₄/16

theorem four_residue (h : EndForm 4 5 4 5 A B u L) (hl : L ≠ 0)
    (hd : R.degree < 16) (hdiv : A ∣ B-R) : R.coeff 15 ≠ 0 := by
  obtain ⟨f,g,ht⟩ := h.compress hl (by decide) (by decide) (by decide) (q := 7) rfl
  obtain ⟨l,hq⟩ := jet_exists 1 2 (by decide : 0 < 4) ht.jet.base
  intro hz
  have he := ht.missing (j := 1) (d := 1) (p := 1) (w := 0) (by decide) (by decide)
    (by decide) rfl rfl hd hz (by simpa using hdiv) hq
  have hn := hq.first_coeff (by decide)
  norm_num [he] at hn
  exact ht.four_first hn.symm

end J2.GD
