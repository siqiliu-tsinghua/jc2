module

public import J2.Seventeen.Distinct

/-! # Extracting the cubic part of the first quartic and the common factor -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Good GD

variable {K : Type*} [Field K] [CharP K 7] {f g l A B : Polynomial K}
variable [IsAlgClosed K] {T R : K[X]} {a b : K}

structure Split (A T : K[X]) (a : K) : Prop where
  base : T.coeff 0 = 1
  factor : A = linear a^3*T
  small : ∀ x, T.rootMultiplicity x ≤ 2
  last : a ≠ 0 → T.natDegree ≤ 1

namespace Quartics
variable (q : Quartics f g l A B)
include q

theorem shift_ne : ∃ d : K, d ≠ 0 ∧ A = B+C d*X^4 := by
  obtain ⟨d,hd⟩ := q.shift
  exact ⟨d,by intro h; exact q.distinct (by simpa [h] using hd),hd⟩

theorem coprime : IsCoprime B A := by
  obtain ⟨d,hd,he⟩ := q.shift_ne
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro x
  change B.eval x ≠ 0 ∨ A.eval x ≠ 0
  by_cases hx : x = 0
  · left
    rw [hx,← coeff_zero_eq_eval_zero,q.b0]
    exact one_ne_zero
  rw [he,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  by_cases h : B.eval x = 0
  · right; rw [h,zero_add]; exact mul_ne_zero hd (pow_ne_zero _ hx)
  exact Or.inl h

omit [IsAlgClosed K] [CharP K 7] in
theorem split : ∃ T a, Split A T a := by
  by_cases h : ∀ x, A.rootMultiplicity x ≤ 2
  · exact ⟨A,0,q.a0,by simp [linear],h,by simp⟩
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := by
    intro e
    have hr := (rootMultiplicity_pos (ne_zero q.a0)).mp (show 0 < A.rootMultiplicity x by omega)
    simp [IsRoot,e,← coeff_zero_eq_eval_zero,q.a0] at hr
  have hd : linear (-x⁻¹)^3 ∣ A := by
    obtain ⟨V,hV⟩ := (le_rootMultiplicity_iff (ne_zero q.a0)).mp hx
    refine ⟨C (-x)^3*V,?_⟩
    rw [hV,linear_at hn,mul_pow,mul_assoc,← mul_assoc (C _ ^ 3),← mul_pow,← map_mul,
      neg_mul_neg,inv_mul_cancel₀ hn,map_one,one_pow,one_mul]
  obtain ⟨T,ht⟩ := hd
  have h₀ := q.a0
  rw [ht,coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,linear_zero,
    one_pow,one_mul,← coeff_zero_eq_eval_zero] at h₀
  have hu := q.bounds.1
  rw [ht,natDegree_mul (pow_ne_zero _ (linear_ne _)) (ne_zero h₀),natDegree_pow,
    linear_at hn,natDegree_mul_C (neg_ne_zero.mpr (inv_ne_zero hn)),natDegree_X_sub_C] at hu
  exact ⟨T,-x⁻¹,h₀,ht,fun y => (order_le_degree T y).trans (by omega),fun _ => by omega⟩

theorem factors (t : Split A T a) :
    ∃ R : K[X], R.coeff 0 = 1 ∧ l = T^2*R^3 ∧ f = linear a^7*T^3*R ∧
      ∀ x, 2 ∣ B.rootMultiplicity x+R.rootMultiplicity x := by
  have ht (x : K) : ∃ v, l.rootMultiplicity x = (T^2).rootMultiplicity x+3*v := by
    rw [order_pow (ne_zero t.base)]
    obtain ⟨ha,hb⟩ := q.orders x
    rw [t.factor,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _))
      (ne_zero t.base)),order_pow (linear_ne _)] at ha
    have hs := t.small x
    by_cases hx : T.rootMultiplicity x = 0
    · exact ⟨l.rootMultiplicity x/3,by omega⟩
    have hz := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K B A).mp q.coprime x
    have hn := (rootMultiplicity_pos (ne_zero t.base)).mp (Nat.pos_of_ne_zero hx)
    change B.eval x ≠ 0 ∨ A.eval x ≠ 0 at hz
    rw [t.factor,eval_mul,show T.eval x = 0 from hn,mul_zero] at hz
    have he := rootMultiplicity_eq_zero (show ¬ B.IsRoot x from hz.resolve_right (by simp))
    have hd := (order_le_degree l x).trans q.dl
    exact ⟨0,by omega⟩
  obtain ⟨R,hr,hl⟩ := power_quotient q.l0 (unit_origin_pow t.base 2) 3 ht
  refine ⟨R,hr,hl,?_,?_⟩
  · apply Good.pow_injective q.f0 (unit_origin_mul
      (unit_origin_mul (unit_origin_pow (linear_zero _) 7) (unit_origin_pow t.base 3)) hr)
      (by decide : 0 < 3)
    rw [q.left,hl,t.factor]
    ring
  intro x
  have hb := (q.orders x).2
  rw [hl,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (ne_zero t.base))
    (pow_ne_zero _ (ne_zero hr))),order_pow (ne_zero t.base),order_pow (ne_zero hr)] at hb
  omega

end Quartics

end J2.Seventeen
