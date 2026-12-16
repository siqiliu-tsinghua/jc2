module

public import J2.GD.TerminalValue
public import J2.GD.Swapped
public import J2.GD.Jet.Quadratic

/-! # The exact fourth power of the quintuple residue at denominator three -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetyFour
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g A B R l : Polynomial K} {u J v : K}

theorem jet_pair (h : GD.Jet 3 2 8 f g) (s : GD.Jet 1 2 3 f l)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 5) :
    f.coeff 3*g.coeff 5 = 2*l.coeff 2^4 ∧ 3*f.coeff 3^2 = 16*l.coeff 2^3 := by
  let a := f.coeff 1
  let t := l.coeff 2
  let r := f.coeff 3-a*t
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ : f.coeff 1 = a := rfl
  have h₂ : f.coeff 2 = 2*t+a^2/4 := by
    have ht := s.first_coeff (by decide)
    have hs := s.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,coeff_zero_eq_eval_zero,s.value] at ht hs
    dsimp [a,t]
    linear_combination -hs/2 + f.coeff 1*ht/4
  have h₃ : f.coeff 3 = r+a*t := (sub_add_cancel ..).symm
  have f4 : f.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f5 : f.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f6 : f.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have f7 : f.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have v1 : g.coeff 1 = 3*a/2 := by
    have he := h.recurrence 1 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁] at he
    linear_combination he/2
  have v2 : g.coeff 2 = 3*(a^2+4*t)/4 := by
    have he := h.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,v1] at he
    linear_combination he/4
  have v3 : g.coeff 3 = (a^3+24*a*t+12*r)/8 := by
    have he := h.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2] at he
    linear_combination he/6
  have v4 : g.coeff 4 = 3*(a^2*t+a*r+2*t^2)/4 := by
    have he := h.recurrence 4 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,f4] at he
    linear_combination he/8
  have v5 : g.coeff 5 = 3*t*(a*t+2*r)/4 := by
    have he := h.recurrence 5 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,f4,f5] at he
    linear_combination he/10
  have v6 : g.coeff 6 = (3*r^2-4*t^3)/8 := by
    have he := h.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,v5,f4,f5,f6] at he
    linear_combination he/12
  have v7 : g.coeff 7 = -3*r*(a*r+4*t^2)/16 := by
    have he := h.recurrence 7 (by decide)
    norm_num [Finset.sum_range_succ,h₀,h₁,h₂,h₃,v1,v2,v3,v4,v5,v6,f4,f5,f6,f7] at he
    linear_combination he/14
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 6)] at v6
  rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < 7)] at v7
  change f.coeff 3*g.coeff 5 = 2*t^4 ∧ 3*f.coeff 3^2 = 16*t^3
  rw [h₃,v5]
  by_cases hr : r = 0
  · rw [hr] at v6
    have ht : t = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      linear_combination 2*v6
    rw [ht,hr]
    norm_num
  have hv : a*r+4*t^2 = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination 16*v7/3
  have ha : a*t+3*r = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination t*hv-8*v6
  rw [show a*t = -3*r by linear_combination ha]
  constructor
  · linear_combination -4*t*v6
  linear_combination -32*v6

theorem jet_law (h : GD.Jet 3 2 8 f g) (s : GD.Jet 1 2 3 f l)
    (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 5) :
    f.coeff 3*g.coeff 5 = 2*l.coeff 2^4 :=
  (jet_pair h s hf hg).1

theorem amplitude_pair (h : EndForm 2 3 5 3 A B u (3*J/2)) (hj : J ≠ 0)
    (hd : R.degree < 10) (hr : R.coeff 9 = v*A.coeff 10) (hv : A ∣ B-R) :
    4*v^4*u = -J ∧ 3*A.coeff 1^2 = 16*u*v^3 := by
  obtain ⟨f,g,t⟩ := h.compress (by simp [hj]) (by decide) (by decide) (by decide) (q := 8) rfl
  have hf : f.natDegree ≤ 3 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 5 := by have := t.large.low; omega
  obtain ⟨l,hl⟩ := GD.jet_exists (f := f) 1 3 (by decide : 0 < 2) t.jet.base
  have he := t.coefficient (v := v) (p := 1) (j := 1) (w := 0) (d := 2)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr)
    (by simpa using hv) hl
  have hh : v = u*l.coeff 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 t.unit)
    simp only [pow_one] at he
    linear_combination -he
  have ht := t.high hf hg rfl rfl
  norm_num at ht
  rw [eq_div_iff (by simp [t.unit])] at ht
  rw [hh]
  obtain ⟨h₁,h₂⟩ := jet_pair t.jet hl hf hg
  constructor
  · linear_combination -2*ht/3 - 2*u^5*h₁
  have ha := congrArg (fun p => coeff p (3*3)) t.small.eqn
  rw [coeff_reflect,revAt_le (by decide),coeff_C_mul,coeff_expand_mul' (by decide)] at ha
  change A.coeff 1 = u^2*f.coeff 3 at ha
  rw [ha]
  linear_combination u^4*h₂

theorem amplitude (h : EndForm 2 3 5 3 A B u (3*J/2)) (hj : J ≠ 0)
    (hd : R.degree < 10) (hr : R.coeff 9 = v*A.coeff 10) (hv : A ∣ B-R) :
    4*v^4*u = -J :=
  (amplitude_pair h hj hd hr hv).1

end J2.TwoNinetyFour
