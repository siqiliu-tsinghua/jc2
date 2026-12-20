module

public import J2.ThreeNinetyOne.Eleven.Seventh

/-! # The unique quadratic in the positive forty-nine case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

omit [CharP K 7] in
theorem expand_quad (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2) :
    t = 1+C (t.coeff 1)*X+C (t.coeff 2)*X^2 := by
  have he := t.as_sum_range_C_mul_X_pow' (show t.natDegree < 3 by omega)
  simpa [Finset.sum_range_succ,ht] using he

theorem quadratic (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (h : Missing (linear a^40*t)) :
    t.coeff 1 = 4*a ∧ t.coeff 2 = 2*a^2 := by
  rw [show linear a^40*t = linear a^5*t*(linear a^5)^7 by ring] at h
  obtain ⟨h₁,h₂⟩ := seventh _ _ (unit_origin_mul (unit_origin_pow (linear_zero a) 5) ht)
    (unit_origin_pow (linear_zero a) 5)
  have hh := expand_quad ht hd
  obtain ⟨h₆,h₇⟩ := h
  rw [h₁] at h₆
  rw [h₂] at h₇
  rw [hh] at h₆ h₇
  norm_num [mul_add,coeff_add,← mul_assoc,coeff_mul_X_pow',coeff_mul_X,coeff_mul_C,lin_coeff,Nat.choose] at h₆ h₇
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  have he : t.coeff 2 = 2*a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 ha)
    linear_combination h₇ - 11161*a^7*hz
  refine ⟨?_,he⟩
  rw [he] at h₆
  apply mul_left_cancel₀ (pow_ne_zero 5 ha)
  linear_combination h₆ - 2*a^6*hz

theorem line_pow (a : K) : linear a^49 = 1 + C (a^49)*X^49 := by
  rw [linear,show 49 = 7^2 from rfl,add_pow_char_pow _ _ 7 2,one_pow,mul_pow,map_pow]

theorem plus_relation (ha : a ≠ 0) (ht : t.coeff 0 = 1)
    (h : Model (linear a^13*t^4) (linear a^4*t^5) l) :
    contract 49 (linear a^32*t^40) = twist t := by
  let g := linear a^4*t^5
  obtain ⟨c,hc⟩ := h.eqn
  have he : l*C c = g^4*C (a^49) := by
    apply mul_right_cancel₀ (pow_ne_zero 49 (X_ne_zero (R := K)))
    unfold g
    rw [mul_assoc,← hc,show (linear a^13*t^4)^5 = (linear a^4*t^5)^4*linear a^49 by ring,
      line_pow]
    ring
  have hc' := congrArg (fun p : K[X] => p.coeff 0) he
  rw [coeff_mul_C,h.l0,coeff_mul_C,unit_origin_pow h.g0,one_mul,one_mul] at hc'
  rw [hc'] at he
  have hl := mul_right_cancel₀ (C_ne_zero.mpr (pow_ne_zero 49 ha)) he
  obtain ⟨_,hr⟩ := h.rel
  change (contract 49 (l*g^45)+X*derivative (contract 49 (l*g^45)))*twist g -
    X*derivative (twist g)*contract 49 (l*g^45) =
    contract 49 ((linear a^13*t^4)^4*g^44)*twist g at hr
  rw [hl,← pow_add,show 4+45 = 49 from rfl,← power,contract_expand 49 (by decide)] at hr
  have hg : twist g = contract 49 ((linear a^13*t^4)^4*g^44) := by
    apply mul_right_cancel₀ (ne_zero (twist_zero h.g0))
    linear_combination hr
  rw [show (linear a^13*t^4)^4*g^44 = linear a^32*t^40*(linear a^4*t^4)^49 by
      unfold g; ring,contract_power,show g = t*(linear a^4*t^4) by unfold g; ring,
    twist,Polynomial.map_mul] at hg
  exact mul_right_cancel₀ (ne_zero (twist_zero
    (unit_origin_mul (unit_origin_pow (linear_zero a) 4) (unit_origin_pow ht 4)))) hg.symm

end J2.ThreeNinetyOne.Eleven
