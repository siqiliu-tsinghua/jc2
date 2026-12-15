module

public import J2.GD.SwapResidue
public import J2.GD.Jet.Truncate
public import J2.GD.JetNonzero

/-! # The quadratic coefficient of the cube root at the sevenfold angle -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial

open GD

variable {K : Type*} [Field K] [CharZero K] {f g l A B W : K[X]} {u J : K}

set_option maxHeartbeats 1200000 in
/-- If the quadratic term of the cube root vanished, the quartic would
be (1+xT)^3+3T^3(a+bT). The two gaps at 8 and 9 then force b=xa
and a=0, respectively. -/
theorem no_gap (h : Jet 5 3 11 f g) (hl : Jet 1 3 3 f l)
    (hf : f.natDegree = 4) (hg : g.natDegree ≤ 7) (hz : l.coeff 2 = 0) : False := by
  let x := l.coeff 1
  let a := (f.coeff 3-x^3)/3
  let b := f.coeff 4/3
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have hl₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  have h₁ := hl.recurrence 1 (by decide)
  have h₂ := hl.recurrence 2 (by decide)
  norm_num [Finset.sum_range_succ,hl₀,hz] at h₁ h₂
  have f1 : f.coeff 1 = 3*x := by unfold x; linear_combination -h₁
  have f2 : f.coeff 2 = 3*x^2 := by
    rw [f1] at h₂
    change 0 = _ at h₂
    unfold x at *
    linear_combination -h₂/2
  have f3 : f.coeff 3 = x^3+3*a := by unfold a; ring
  have f4 : f.coeff 4 = 3*b := by unfold b; ring
  have f5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f7 : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f8 : f.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f9 : f.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g8 : g.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g9 : g.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e1 := h.recurrence 1 (by decide)
  have e2 := h.recurrence 2 (by decide)
  have e3 := h.recurrence 3 (by decide)
  have e4 := h.recurrence 4 (by decide)
  have e5 := h.recurrence 5 (by decide)
  have e6 := h.recurrence 6 (by decide)
  have e7 := h.recurrence 7 (by decide)
  have e8 := h.recurrence 8 (by decide)
  have e9 := h.recurrence 9 (by decide)
  norm_num [Finset.sum_range_succ,h₀,f1,f2,f3,f4,f5,f6,f7,f8,f9,g8,g9]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have g1 : g.coeff 1 = 5*x := by linear_combination e1/3
  rw [g1] at e2 e3 e4 e5
  have g2 : g.coeff 2 = 10*x^2 := by linear_combination e2/6
  rw [g2] at e3 e4 e5 e6
  have g3 : g.coeff 3 = 10*x^3+5*a := by linear_combination e3/9
  rw [g3] at e4 e5 e6 e7
  have g4 : g.coeff 4 = 5*x^4+10*x*a+5*b := by linear_combination e4/12
  rw [g4] at e5 e6 e7 e8
  have g5 : g.coeff 5 = x^5+5*x^2*a+10*x*b := by linear_combination e5/15
  rw [g5] at e6 e7 e9
  have g6 : g.coeff 6 = 5*x^2*b+5*a^2 := by linear_combination e6/18
  rw [g6] at e7 e8 e9
  have g7 : g.coeff 7 = 10*a*b-5*x*a^2 := by linear_combination e7/21
  rw [g7] at e8 e9
  have he : b = x*a := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination e8/(-120)))
  rw [he] at e9
  have ha : a = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination e9/45)
  have hn : f.coeff 4 ≠ 0 := by
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h'; rw [h',natDegree_zero] at hf; contradiction)
  exact hn (by rw [f4,he,ha,mul_zero,mul_zero])

theorem pole (h : EndForm 3 5 7 5 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 35) (hr : W.coeff 34 = 0) (ht : B ∣ X^2*A^2-W) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨c,hc,he⟩ := t.bracket
  have hw := theta_le 5 3 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hw
  have ha := t.small.low
  have hb := t.large.low
  obtain ⟨l,hl,_⟩ := jet_truncate 1 t.rp (by decide : 0 < 2+1) t.jet.base
  exact no_gap t.jet hl (by omega) (by omega) (t.swap_missing (p := 2) (j := 1)
    (d := 2) (w := 2) (by decide) (by decide) (by decide) (by decide) rfl rfl
    hd hr (by simpa using ht) hl)

end J2.QuarticSeven
