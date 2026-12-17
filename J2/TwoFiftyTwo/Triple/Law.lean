module

public import J2.GD.TerminalValue
public import J2.GD.Jet.Quadratic

/-! # The two possible amplitudes for a triple root at width 9/7 -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Triple
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B R f g : Polynomial K} {u v J : K}

theorem source_pair (h : Jet 7 5 5 f g) (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 3)
    (ht : theta 7 5 f g = C J*X^5) :
    (625*J+7*f.coeff 1^5 = 0 ∧ 5*f.coeff 2 = f.coeff 1^2) ∨
    (625*J+42*f.coeff 1^5 = 0 ∧ 5*f.coeff 2 = 2*f.coeff 1^2) := by
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hf 0 (by decide)
  have h₃ := h.quadratic hf 1 (by decide)
  have h₄ := h.quadratic hf 2 (by decide)
  have h₅ := theta_recurrence 7 5 g h.base 5
  have ha (i) (hi : 2 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hb (i) (hi : 3 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  norm_num [ht,Finset.sum_range_succ,coeff_C_mul_X_pow,h₀,ha 3 (by decide),ha 4 (by decide),
    ha 5 (by decide),hb 4 (by decide),hb 5 (by decide)] at h₁ h₂ h₃ h₄ h₅
  have e₂ : 25*g.coeff 2 = 7*f.coeff 1^2+35*f.coeff 2 := by
    linear_combination (5/2)*h₂+f.coeff 1*h₁
  have e₃ : 125*g.coeff 3 = 70*f.coeff 1*f.coeff 2-7*f.coeff 1^3 := by
    linear_combination (25/3)*h₃-f.coeff 1*e₂+15*f.coeff 2*h₁
  have he : (5*f.coeff 2-f.coeff 1^2)*(5*f.coeff 2-2*f.coeff 1^2) = 0 := by
    linear_combination (-125*h₄+8*f.coeff 1*e₃-20*f.coeff 2*e₂)/28
  have hx : 625*J+5*f.coeff 2*(70*f.coeff 1*f.coeff 2-7*f.coeff 1^3) = 0 := by
    linear_combination 625*h₅-5*f.coeff 2*e₃
  rcases mul_eq_zero.mp he with h|h
  · left
    refine ⟨?_,sub_eq_zero.mp h⟩
    rw [show f.coeff 2 = f.coeff 1^2/5 by linear_combination h/5] at hx
    linear_combination hx
  right
  refine ⟨?_,sub_eq_zero.mp h⟩
  rw [show f.coeff 2 = 2*f.coeff 1^2/5 by linear_combination h/5] at hx
  linear_combination hx

set_option maxHeartbeats 700000 in
theorem law (h : EndForm 5 7 3 7 A B u (7*J)) (hn : J ≠ 0)
    (hd : R.degree < 15) (hr : R.coeff 14 = v*A.coeff 15)
    (hdiv : A ∣ B-R) :
    32*J+35*u^2*v^5 = 0 ∨ 32*J+210*u^2*v^5 = 0 := by
  obtain ⟨f,g,ht⟩ := h.compress (q := 5) (by norm_num [hn]) (by decide)
    (by decide) (by decide) rfl
  have hu := ht.unit
  have hθ := ht.small.bracket ht.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    ht.bp ht.da.le ht.db.le rfl (s := 5) rfl h.eqn
  have hz := (source_pair ht.jet (by have := ht.small.low; omega)
    (by have := ht.large.low; omega) hθ).imp And.left And.left
  obtain ⟨l,hl⟩ := jet_exists 2 2 (by decide : 0 < 5) ht.jet.base
  have hv := ht.coefficient (p := 1) (j := 1) (e := 2) (w := 0) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd (by rwa [pow_one]) (by simpa) hl
  have hh := hl.first_coeff (by decide)
  norm_num at hh hv hz
  have he : 5*v = 2*u^2*f.coeff 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    linear_combination -5*hv+u^7*hh
  have hp := congrArg (fun x : K => x^5) he
  rcases hz with hz|hz <;> field_simp at hz
  · left
    linear_combination (32/625)*hz + (35/3125)*u^2*hp
  right
  linear_combination (32/625)*hz + (210/3125)*u^2*hp

end J2.TwoFiftyTwo.Triple
