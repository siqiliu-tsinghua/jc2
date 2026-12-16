module

public import J2.GD.Terminal
public import J2.GD.Jet.Truncate

/-! # The second square-root coefficient at the eightfold child -/

@[expose] public section
noncomputable section
namespace J2.FourteenSix
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g l A B W : K[X]} {u J : K}

set_option maxHeartbeats 900000 in
/-- If the quadratic term of the square root is absent then
f=(1+xT)^2+2aT^3. The coefficient of T^9 in f^(5/2) is 5a^3/2. -/
theorem no_gap (h : Jet 5 2 11 f g) (hl : Jet 1 2 3 f l)
    (hf : f.natDegree = 3) (hg : g.natDegree ≤ 8) (hz : l.coeff 2 = 0) : False := by
  let x := l.coeff 1
  let a := f.coeff 3/2
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have hl₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
  have h₁ := hl.recurrence 1 (by decide)
  have h₂ := hl.recurrence 2 (by decide)
  norm_num [Finset.sum_range_succ,hl₀,hz] at h₁ h₂
  have f1 : f.coeff 1 = 2*x := by unfold x; linear_combination -h₁
  have f2 : f.coeff 2 = x^2 := by
    rw [f1] at h₂
    unfold x at *
    linear_combination -h₂/2
  have f3 : f.coeff 3 = 2*a := by unfold a; ring
  have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f7 : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f8 : f.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f9 : f.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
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
  norm_num [Finset.sum_range_succ,h₀,f1,f2,f3,f4,f5,f6,f7,f8,f9,g9]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9
  have g1 : g.coeff 1 = 5*x := by linear_combination e1/2
  rw [g1] at e2 e3 e4
  have g2 : g.coeff 2 = 10*x^2 := by linear_combination e2/4
  rw [g2] at e3 e4 e5
  have g3 : g.coeff 3 = 10*x^3+5*a := by linear_combination e3/6
  rw [g3] at e4 e5 e6
  have g4 : g.coeff 4 = 5*x^4+15*x*a := by linear_combination e4/8
  rw [g4] at e5 e6 e7
  have g5 : g.coeff 5 = x^5+15*x^2*a := by linear_combination e5/10
  rw [g5] at e6 e8
  have g6 : g.coeff 6 = 5*x^3*a+15*a^2/2 := by linear_combination e6/12
  rw [g6] at e7 e8 e9
  have g7 : g.coeff 7 = 15*x*a^2/2 := by linear_combination e7/14
  rw [g7] at e8 e9
  have g8 : g.coeff 8 = 0 := by linear_combination e8/16
  rw [g8] at e9
  have ha : a = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination -e9/45)
  have hn : f.coeff 3 ≠ 0 := by
    rw [← hf,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h'; rw [h',natDegree_zero] at hf; contradiction)
  exact hn (by rw [f3,ha,mul_zero])

theorem obstruction (h : EndForm 2 5 8 5 A B u J) (hn : J ≠ 0)
    (hd : W.degree < 32) (hr : W.coeff 31 = 0) (ht : A^2 ∣ X*B-W) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 11) rfl
  obtain ⟨c,hc,he⟩ := t.bracket
  have hw := theta_le 5 2 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hw
  have ha := t.small.low
  have hb := t.large.low
  obtain ⟨l,hl,_⟩ := jet_truncate 1 t.rp (by decide : 0 < 2+1) t.jet.base
  exact no_gap t.jet hl (by omega) (by omega) (t.missing (p := 1) (j := 2)
    (d := 2) (w := 1) (by decide) (by decide) (by decide) rfl rfl
    hd hr (by simpa only [pow_one] using ht) hl)

end J2.FourteenSix
