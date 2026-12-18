module

public import J2.Orbit360.AxisTranslate
public import J2.Orbit360.AxisTangents
public import J2.Orbit360.AxisLeading

/-! # The quintic axis obstruction -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

namespace Quint
variable {K : Type*} [Field K] {p q r u w v f g l h P Q R S T : K[X]}
    {a b c d e t z : K} {n m i j k s : ℕ}

variable [CharZero K]

theorem normalized (x : Near p q r) (hp : p.natDegree = 6) (hq : q.natDegree = 10)
    (hd : p.coeff 5 = 0) (hr : r.natDegree ≤ 14) (hz : AxisZero p q)
    (h : AxisFour.Regular p q) : False := by
  obtain ⟨he,h₉,h₃,h₇⟩ := gaps x hp hq hd hr hz
  have hv := quotient_head q
  have hu : Head (p-X*C (p.coeff 1)) 6 (p.coeff 6) := by
    simpa only [sub_zero] using (Head.at_degree hp).sub
      (Head.lower (n := 6) (natDegree_mul_le.trans_lt (by simp)))
  have hw : Head (q-X*oddQuotient q) 10 (q.coeff 10) := by
    simpa only [sub_zero] using (Head.at_degree hq).sub
      (Head.lower (n := 10) ((Head.variable_head.mul hv).bound.trans_lt (by decide)))
  obtain ⟨hp',hq'⟩ := mismatch x (sub_add_cancel ..).symm (sub_add_cancel ..).symm
    (odd_p hp hd h₃) (odd_q hq h₉ h₇) hu hw hv hr (top_ne hp (by decide))
    (top_ne hq (by decide)) he
  have hq₁ := congrArg (eval (0:K)) hq'
  simp [oddQuotient] at hq₁
  apply h 0
  · rw [← coeff_zero_eq_eval_zero,coeff_derivative,hp',zero_mul]
  · rw [← coeff_zero_eq_eval_zero,coeff_derivative,hq₁,zero_mul]

theorem obstruction (x : Near p q r) (hp : p.natDegree = 6) (hq : q.natDegree = 10)
    (hr : r.natDegree ≤ 14) (hz : AxisZero p q) (h : AxisFour.Regular p q) : False := by
  obtain ⟨t,ht⟩ := depress hp
  exact normalized (x.translate t) (by simp [natDegree_comp,hp]) (by simp [natDegree_comp,hq])
    ht (by simpa [natDegree_comp] using hr) (hz.translate t) (regular_translate h t)

end Quint

end J2.Orbit360
