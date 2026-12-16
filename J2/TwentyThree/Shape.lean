module

public import J2.TwentyThree.Model
public import J2.Cover.Orbit

/-! # Factoring the reduced angle into a seventh power and a quadratic -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Good

variable {K : Type*} [Field K] [IsAlgClosed K] {f g l A B T : K[X]}

/-- Quadratics whose multiplicities agree modulo two either coincide
or both have only even orders. -/
theorem quadratics_parity (hb : B.coeff 0 = 1) (ht : T.coeff 0 = 1)
    (db : B.natDegree ≤ 2) (dt : T.natDegree ≤ 2)
    (ho : ∀ x, B.rootMultiplicity x % 2 = T.rootMultiplicity x % 2) :
    T = B ∨ ∃ U V : K[X], U.coeff 0 = 1 ∧ V.coeff 0 = 1 ∧ B = U^2 ∧ T = V^2 := by
  by_cases he : ∀ x, 2 ∣ B.rootMultiplicity x
  · have he' (x : K) : 2 ∣ T.rootMultiplicity x := by
      have := he x
      have := ho x
      omega
    obtain ⟨U,hu,hu'⟩ := power_of_orders hb 2 he
    obtain ⟨V,hv,hv'⟩ := power_of_orders ht 2 he'
    exact .inr ⟨U,V,hu,hv,hu',hv'⟩
  push Not at he
  obtain ⟨x,hx⟩ := he
  have := ho x
  have := (order_le_degree T x).trans dt
  have := (order_le_degree B x).trans db
  left
  apply orders_eq ht hb
  intro y
  by_cases hy : x = y
  · subst y; omega
  have := Cover.two_orders (ne_zero hb) hy
  have := Cover.two_orders (ne_zero ht) hy
  have := ho y
  omega

namespace Quadratics
variable (q : Quadratics f g l A B)
include q

omit [IsAlgClosed K] in
theorem orders_at (x : K) :
    3*f.rootMultiplicity x = l.rootMultiplicity x+19*A.rootMultiplicity x ∧
    2*g.rootMultiplicity x = l.rootMultiplicity x+19*B.rootMultiplicity x := by
  have ha := congrArg (fun F : K[X] => F.rootMultiplicity x) q.left
  have hb := congrArg (fun F : K[X] => F.rootMultiplicity x) q.right
  rw [order_pow (ne_zero q.f0),rootMultiplicity_mul
    (mul_ne_zero (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.a0))),order_pow (ne_zero q.a0)] at ha
  rw [order_pow (ne_zero q.g0),rootMultiplicity_mul
    (mul_ne_zero (ne_zero q.l0) (pow_ne_zero _ (ne_zero q.b0))),order_pow (ne_zero q.b0)] at hb
  exact ⟨ha,hb⟩

omit [IsAlgClosed K] in
theorem together (x : K) (ha : 0 < A.rootMultiplicity x) (hb : 0 < B.rootMultiplicity x) :
    A = B := by
  have ht := (rootMultiplicity_pos (ne_zero q.a0)).mp ha
  have hs := (rootMultiplicity_pos (ne_zero q.b0)).mp hb
  have hx : x ≠ 0 := by
    rintro rfl
    exact one_ne_zero (q.a0.symm.trans ((coeff_zero_eq_eval_zero A).trans ht))
  obtain ⟨d,hd⟩ := q.shift
  rw [IsRoot,hd,eval_add,hs,eval_mul,eval_C,eval_pow,eval_X,zero_add] at ht
  rw [hd,(mul_eq_zero.mp ht).resolve_right (pow_ne_zero 2 hx),map_zero,zero_mul,add_zero]

theorem factors :
    ∃ T : K[X], T.coeff 0 = 1 ∧ f = A^7*T ∧ 2*A.natDegree+3*T.natDegree ≤ 8 ∧
      (T = B ∨ ∃ U V : K[X], U.coeff 0 = 1 ∧ V.coeff 0 = 1 ∧ B = U^2 ∧ T = V^2) := by
  obtain ⟨da,db⟩ := q.bounds
  have h (x : K) : ∃ n : ℕ, l.rootMultiplicity x = (A^2).rootMultiplicity x + 3*n := by
    rw [order_pow (ne_zero q.a0)]
    obtain ⟨hf,hg⟩ := q.orders_at x
    have := (order_le_degree A x).trans da
    refine ⟨(l.rootMultiplicity x-2*A.rootMultiplicity x)/3,?_⟩
    by_cases ha : 0 < A.rootMultiplicity x
    · by_cases hb : 0 < B.rootMultiplicity x
      · rw [← q.together x ha hb] at hg
        rcases (by omega : A.rootMultiplicity x = 1 ∨ A.rootMultiplicity x = 2) with ha|ha <;> omega
      omega
    omega
  obtain ⟨T,ht,he⟩ := power_quotient q.l0 (unit_origin_pow q.a0 2) 3 h
  have hd := q.dl
  rw [he,natDegree_mul (pow_ne_zero _ (ne_zero q.a0)) (pow_ne_zero _ (ne_zero ht)),
    natDegree_pow,natDegree_pow] at hd
  refine ⟨T,ht,pow_injective q.f0 (unit_origin_mul (unit_origin_pow q.a0 7) ht) (m := 3)
    (by decide) ?_,hd,quadratics_parity q.b0 ht db (by omega) ?_⟩
  · rw [q.left,he]; ring
  intro x
  have hh := (q.orders_at x).2
  rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (ne_zero q.a0))
    (pow_ne_zero _ (ne_zero ht))),order_pow (ne_zero q.a0),order_pow (ne_zero ht)] at hh
  omega

end Quadratics

end J2.TwentyThree
