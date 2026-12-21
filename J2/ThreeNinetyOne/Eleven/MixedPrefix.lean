module

public import J2.ThreeNinetyOne.Eleven.Stationary

/-! # The fifth-degree truncation at all three positions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven.Mixed
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

variable [CharP K 7]

theorem low_mul (t : K[X]) (ht : t.coeff 0 = 1) : Agree 6 (t^7) 1 := by
  have hx := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show (t-1).coeff 0 = 0 by
    rw [coeff_sub,ht,coeff_one_zero,sub_self])) 7
  rw [sub_pow_char _ _ (p:=7),one_pow] at hx
  exact (pow_dvd_pow X (by decide : 6 ≤ 7)).trans hx

def form (a b c : K) := L a^40*L b^13*L c

theorem truncation (hb : b ≠ 0) (ht : Agree 6 (form a b c) t) (dt : t.natDegree ≤ 5) :
    t*L b = L a^5*L c-C ((b-a)^5*(b-c))*X^6 := by
  have he : Agree 6 (t*L b) (L a^5*L c) := by
    apply (ht.symm.mul (.refl _)).trans
    rw [show form a b c*L b = L a^5*L c*(L a^5*L b^2)^7 by unfold form; ring]
    simpa only [mul_one] using (Agree.refl (L a^5*L c)).mul
      (low_mul _ (unit_origin_mul (unit_origin_pow (linear_zero a) 5)
        (unit_origin_pow (linear_zero b) 2)))
  obtain ⟨w,hw⟩ := he.symm
  have hd : w.natDegree = 0 := by
    by_cases hw₀ : w = 0
    · simp [hw₀]
    have hv : (L a^5*L c-t*L b).natDegree ≤ 6 := by unfold linear; compute_degree; omega
    rw [hw,natDegree_mul (pow_ne_zero _ X_ne_zero) hw₀,natDegree_X_pow] at hv
    omega
  have hc := eq_C_of_natDegree_eq_zero hd
  rw [hc] at hw
  have hv := congrArg (eval (place b)) hw
  rw [eval_sub,eval_mul,eval_pow,linear_place hb,linear_place hb,eval_mul,at_self hb,
    mul_zero,sub_zero,eval_mul,eval_pow,eval_X,eval_C,place] at hv
  have hs : w.coeff 0 = (b-a)^5*(b-c) := by
    field_simp at hv
    linear_combination -hv
  rw [hs] at hw
  linear_combination -hw

omit [CharP K 7] in
theorem first_value (ha : a ≠ 0) (hn : a ≠ b)
    (ht : t*L b = L a^5*L c-C ((b-a)^5*(b-c))*X^6) :
    a^5*t.eval (place a) = (b-a)^4*(b-c) := by
  have hx := congrArg (eval (place a)) ht
  rw [eval_mul,linear_place ha,eval_sub,eval_mul,eval_pow,at_self ha,zero_pow
    (by decide : 5 ≠ 0),zero_mul,eval_mul,eval_C,eval_pow,eval_X] at hx
  generalize t.eval (place a) = y at hx ⊢
  rw [place] at hx
  field_simp at hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hx

omit [CharP K 7] in
theorem last_value (hc : c ≠ 0) (hn : c ≠ b)
    (ht : t*L b = L a^5*L c-C ((b-a)^5*(b-c))*X^6) :
    c^5*t.eval (place c) = (b-a)^5 := by
  have hx := congrArg (eval (place c)) ht
  rw [eval_mul,linear_place hc,eval_sub,eval_mul,at_self hc,mul_zero,eval_mul,
    eval_C,eval_pow,eval_X] at hx
  generalize t.eval (place c) = y at hx ⊢
  rw [place] at hx
  field_simp at hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination hx

theorem middle_value (hb : b ≠ 0)
    (ht : t*L b = L a^5*L c-C ((b-a)^5*(b-c))*X^6) :
    b^5*t.eval (place b) = (b-a)^4*(2*c-a-b) := by
  have hl (x : K) : derivative (L x) = C x := by simp [linear]
  have he := congrArg derivative ht
  rw [derivative_mul,hl,derivative_sub,derivative_mul,derivative_pow,hl,hl,
    derivative_C_mul,derivative_X_pow] at he
  have hx := congrArg (eval (place b)) he
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_pow,eval_X,at_self hb,
    mul_zero,zero_add,linear_place hb] at hx
  generalize t.eval (place b) = y at hx ⊢
  rw [place] at hx
  norm_num at hx
  field_simp at hx
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  apply mul_left_cancel₀ hb
  linear_combination hx + b*(b-a)^4*(b-c)*hz

end J2.ThreeNinetyOne.Eleven.Mixed
