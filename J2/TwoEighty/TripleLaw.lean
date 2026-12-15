module

public import J2.GD.TerminalValue
public import J2.GD.Positive.Theta
public import J2.GD.Jet.Quadratic

/-! # The linear Gelfand–Dickey corner with orders six and fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B R f g : K[X]} {u a J v : K}

abbrev Three (A B f g : K[X]) (u J : K) := Terminal 2 5 3 5 4 A B f g u J

theorem triple_equation (h : Three A B f g u J) :
    25*u^7*(f.coeff 1)^4 = -16*J := by
  obtain ⟨s,hs,he⟩ := h.bracket
  have ht := theta_le 5 2 f g
  rw [he,natDegree_C_mul hs,natDegree_X_pow] at ht
  have df : f.natDegree = 1 := by have := h.small.low; have := h.large.low; omega
  have dg : g.natDegree = 3 := by have := h.large.low; omega
  have hf (j : ℕ) (hj : 1 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g₁ : g.coeff 1 = 5*(f.coeff 1)/2 := by
    have hh := h.jet.first_coeff (by decide)
    norm_num at hh
    linear_combination hh/2
  have g₂ : g.coeff 2 = 15*(f.coeff 1)^2/8 := by
    have hh := h.jet.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,hf,g₁] at hh
    linear_combination hh/4
  have g₃ : g.coeff 3 = 5*(f.coeff 1)^3/16 := by
    have hh := h.jet.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,hf,g₂] at hh
    linear_combination hh/6
  have hb := h.small.bracket h.large (pow_ne_zero _ h.unit) (pow_ne_zero _ h.unit) h.bp
    h.da.le h.db.le (s := 4) (by decide) rfl h.eqn
  have hh := theta_top 5 2 f g
  rw [hb,← coeff_natDegree,← coeff_natDegree,df,dg,coeff_C_mul,
    show 1+3 = 4 from rfl,coeff_X_pow_self,g₃] at hh
  norm_num at hh
  field_simp [h.unit] at hh
  linear_combination hh

theorem triple_law (h : Three A B f g u J) (ha : a ≠ 0) (hd : R.degree < 12)
    (hr : R.coeff 11 = v*(A^2).coeff 12) (hv : A^2 ∣ C a*X*B-R) :
    ∃ x : K, 2*v = a*u*x ∧ 25*u^7*x^4 = -16*J := by
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 2 (by decide : 0 < 2) h.jet.base
  have ht : (u^5)^1*l.coeff 1 = (a⁻¹*v)*(u^2)^2 := by
    apply h.coefficient (R := C a⁻¹*R) (w := 1) (by decide) (by decide) (by decide) rfl rfl _ _ _ hl
    · rwa [degree_C_mul (inv_ne_zero ha)]
    · rw [coeff_C_mul,show 2*(2*3)-1 = 11 from rfl,hr,mul_assoc]
    · have he := dvd_mul_of_dvd_right hv (C a⁻¹)
      rw [pow_one,pow_one]
      rwa [mul_sub,← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at he
  refine ⟨_,?_,triple_equation h⟩
  have hh := hl.first_coeff (by decide)
  norm_num at hh
  field_simp [h.unit] at ht
  linear_combination -2*ht + a*u*hh

end J2.TwoEighty
