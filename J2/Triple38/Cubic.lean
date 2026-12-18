module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # The second cube-root coefficient at a simple cubic with an integral terminal slope -/

@[expose] public section
noncomputable section
namespace J2.Triple38
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {u L : K} {A B T : K[X]}

set_option maxHeartbeats 900000 in
theorem cubic (h : EndForm 3 8 1 1 A B u L) (hn : L ≠ 0)
    (hd : T.degree < 15) (hr : T.coeff 14 = 0) (ht : A^5 ∣ B^2-T) : False := by
  obtain ⟨f,g,t⟩ := h.compress hn (by decide) (by decide) (by decide) (q := 10) rfl
  have hf : f.natDegree ≤ 3 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 8 := by have := t.large.low; omega
  obtain ⟨l,hl⟩ := GD.jet_exists 1 3 (by decide : 0 < 3) t.jet.base
  have hv := t.missing (p := 2) (j := 5) (d := 2) (w := 0) (by decide)
    (by decide) (by decide) rfl rfl hd hr (by simpa using ht) hl
  let a := l.coeff 1
  let b := f.coeff 3 - a^3
  have ha : f.coeff 1 = 3*a := by simpa [a] using (hl.first_coeff (by decide)).symm
  have hc : f.coeff 2 = 3*a^2 := by
    have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hl.value]
    have h₂ := hl.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,hv,ha,h₀,show l.coeff 1 = a from rfl] at h₂
    linear_combination -h₂/2
  have hb : f.coeff 3 = a^3+b := by unfold b; ring
  obtain ⟨c,hc',he⟩ := t.bracket
  have e10 := GD.theta_recurrence 8 3 g t.jet.base 10
  rw [he,coeff_C_mul,coeff_X_pow_self,mul_one] at e10
  have hF (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have hG (i : ℕ) (hi : 8 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  have e1 := t.jet.recurrence 1 (by decide)
  have e2 := t.jet.recurrence 2 (by decide)
  have e3 := t.jet.recurrence 3 (by decide)
  have e4 := t.jet.recurrence 4 (by decide)
  have e5 := t.jet.recurrence 5 (by decide)
  have e6 := t.jet.recurrence 6 (by decide)
  have e7 := t.jet.recurrence 7 (by decide)
  have e8 := t.jet.recurrence 8 (by decide)
  have e9 := t.jet.recurrence 9 (by decide)
  norm_num [Finset.sum_range_succ,t.large.base,ha,hb,hc,hF,hG] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have g1 : g.coeff 1 = 8*a := by linear_combination e1/3
  rw [g1] at e2 e3 e4
  have g2 : g.coeff 2 = 28*a^2 := by linear_combination e2/6
  rw [g2] at e3 e4 e5
  have g3 : g.coeff 3 = 56*a^3+8*b/3 := by linear_combination e3/9
  rw [g3] at e4 e5 e6
  have g4 : g.coeff 4 = 70*a^4+40*a*b/3 := by linear_combination e4/12
  rw [g4] at e5 e6 e7
  have g5 : g.coeff 5 = 56*a^5+80*a^2*b/3 := by linear_combination e5/15
  rw [g5] at e6 e7 e8
  have g6 : g.coeff 6 = 28*a^6+80*a^3*b/3+20*b^2/9 := by linear_combination e6/18
  rw [g6] at e7 e8 e9
  have g7 : g.coeff 7 = 8*a^7+40*a^4*b/3+40*a*b^2/9 := by linear_combination e7/21
  rw [g7] at e8 e9 e10
  have g8 : g.coeff 8 = a^8+8*a^5*b/3+20*a^2*b^2/9 := by linear_combination e8/24
  rw [g8] at e9 e10
  have h₀ : b = 0 := eq_zero_of_pow_eq_zero (n := 3) (by linear_combination -3*e9/40)
  rw [h₀] at e10
  exact hc' (by linear_combination e10)

end J2.Triple38
