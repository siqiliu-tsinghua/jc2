module

public import J2.FourHundred.AxisSeries

/-! # The three gaps for the first, second and fourth powers of the cubic root -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

theorem project_coeff (hi : Agree 24 (w*v) 1) (g : K[X]) (m : ℕ) (hn : n+3 < 24) :
    (w^(m+1)*g.comp (X^3*v)).coeff (n+3) =
      g.coeff 0 * (w^(m+1)).coeff (n+3)+(w^m*g.divX.comp (X^3*v)).coeff n := by
  rw [(projected hi g m).coeff hn,coeff_add,coeff_C_mul,coeff_X_pow_mul]

theorem coeff_first (v g : K[X]) :
    ((1:K[X])*g.comp (X^3*v)).coeff 1 = 0 := by
  rw [composed_step,coeff_add,mul_one,coeff_C,ite_eq_right (by decide),zero_add]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by decide : 1 < 3)

namespace Series
variable (h : Series s p q w v f)
include h

theorem cubic : Agree 24 (w^3) p := by simpa only [Agree,pow_one] using h.root.agree

theorem one_gap : w.coeff 4 = 0 := by
  obtain ⟨g,hg,hh⟩ := inv_mod h.unit 7
  have h₁ : Agree 24 (f.comp (X^3*v)*g.comp (X^3*v)) 1 := by
    simpa only [Agree,sub_comp,mul_comp,one_comp] using compose_order hh v
  have he : Agree 24 (p^2) (q*(w^1*g.comp (X^3*v))) := by
    refine ((h.cubic.symm.pow 2).trans ?_).trans (h.shape.symm.mul (Agree.refl _))
    rw [show w^5*f.comp (X^3*v)*(w^1*g.comp (X^3*v)) =
      (w^3)^2*(f.comp (X^3*v)*g.comp (X^3*v)) by ring]
    simpa only [mul_one] using (Agree.refl ((w^3)^2)).mul h₁.symm
  have ht := h.down.missing h.second he (by decide)
  rw [project_coeff h.inverse g 0 (by decide : 1+3 < 24),coeff_zero_eq_eval_zero,hg,
    pow_zero,coeff_first,pow_one,one_mul,add_zero] at ht
  exact ht

theorem two_gap : (w^2).coeff 7 = 0 := by
  have he : Agree 24 q (p*(w^2*f.comp (X^3*v))) := by
    apply h.shape.trans
    rw [show w^5 = w^3*w^2 by ring,mul_assoc]
    exact h.cubic.mul (Agree.refl _)
  have ht := h.up.missing h.first he (by decide)
  rw [project_coeff h.inverse f 1 (by decide : 4+3 < 24),
    project_coeff h.inverse _ 0 (by decide : 1+3 < 24),pow_zero,coeff_first,pow_one,
    h.one_gap,mul_zero,zero_add,add_zero,coeff_zero_eq_eval_zero,h.unit,one_mul] at ht
  exact ht

theorem four_gap : (w^4).coeff 13 = 0 := by
  have he : Agree 24 (q^2) (p^2*(w^4*(f^2).comp (X^3*v))) := by
    apply (h.shape.pow 2).trans
    rw [pow_comp,mul_pow,show (w^5)^2 = (w^3)^2*w^4 by ring,mul_assoc]
    exact (h.cubic.pow 2).mul (Agree.refl _)
  have ht := h.square.missing (by simp [h.first]) he (by decide)
  have hc : (w^3).coeff 10 = 0 :=
    (h.cubic.coeff (by decide : 10 < 24)).trans (coeff_eq_zero_of_natDegree_lt
      (h.dp.trans_lt (by decide)))
  rw [project_coeff h.inverse _ 3 (by decide : 10+3 < 24),
    project_coeff h.inverse _ 2 (by decide : 7+3 < 24),
    project_coeff h.inverse _ 1 (by decide : 4+3 < 24),
    project_coeff h.inverse _ 0 (by decide : 1+3 < 24),pow_zero,coeff_first,pow_one,
    h.one_gap,h.two_gap,hc,coeff_zero_eq_eval_zero,eval_pow,h.unit] at ht
  simpa using ht

end Series

end J2.FourHundred.Axis
