module

public import J2.Octuple380.Pure
public import J2.Good.OrderPower

/-! # Four factors from the reduced multiplicity congruence -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

open Good GD
local notation "δ" => GD.radial
local notation "Φ" => frobenius K 7

structure Factors (A B E D : K[X]) : Prop where
  a0 : A.coeff 0 = 1
  b0 : B.coeff 0 = 1
  e0 : E.coeff 0 = 1
  d0 : D.coeff 0 = 1
  df : 2*A.natDegree+B.natDegree+7*D.natDegree ≤ 8
  dg : A.natDegree+4*B.natDegree+7*E.natDegree ≤ 13

variable [CharP K 7]

theorem Special.orders (h : Special f g L c) (x : K) :
    5*f.rootMultiplicity x % 7 = 3*g.rootMultiplicity x % 7 := by
  have he := h.flat
  rw [theta_eq] at he
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left X_ne_zero)
  rw [mul_right_comm] at hh
  exact Good.orders 7 5 3 (ne_zero h.balance.f0) (ne_zero h.balance.g0) hh x

omit [CharP K 7] in
theorem factors_at_zero (hg : g.coeff 0 = 1) :
    ∃ A B : K[X], A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧
      ∀ x : K, A.rootMultiplicity x = g.rootMultiplicity x % 7 % 4 ∧
        B.rootMultiplicity x = g.rootMultiplicity x % 7 / 4 := by
  classical
  have h₀ : 0 ∉ g.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots (ne_zero hg),IsRoot,← coeff_zero_eq_eval_zero,hg]
    exact one_ne_zero
  obtain ⟨A,ha,hA⟩ := order_table _ h₀ (fun x => g.rootMultiplicity x % 7 % 4)
  obtain ⟨B,hb,hB⟩ := order_table _ h₀ (fun x => g.rootMultiplicity x % 7 / 4)
  refine ⟨A,B,ha,hb,fun x => ?_⟩
  rw [hA,hB]
  split
  · exact ⟨rfl,rfl⟩
  next hn =>
    rw [Multiset.mem_toFinset,mem_roots (ne_zero hg)] at hn
    rw [rootMultiplicity_eq_zero hn]
    decide

theorem Special.factor [IsAlgClosed K] (h : Special f g L c) :
    ∃ A B E D : K[X], Factors A B E D ∧ f = A^2*B*D^7 ∧ g = A*B^4*E^7 := by
  obtain ⟨A,B,ha,hb,ho⟩ := factors_at_zero h.balance.g0
  have na := ne_zero ha
  have nb := ne_zero hb
  obtain ⟨D,hd,hf⟩ := power_quotient h.balance.f0
    (unit_origin_mul (unit_origin_pow ha 2) hb) 7 (fun x => by
      refine ⟨f.rootMultiplicity x / 7,?_⟩
      rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ na) nb),order_pow na,
        (ho x).1,(ho x).2]
      have := h.orders x
      omega)
  obtain ⟨E,he,hg⟩ := power_quotient h.balance.g0
    (unit_origin_mul ha (unit_origin_pow hb 4)) 7 (fun x => by
      refine ⟨g.rootMultiplicity x / 7,?_⟩
      rw [rootMultiplicity_mul (mul_ne_zero na (pow_ne_zero _ nb)),order_pow nb,
        (ho x).1,(ho x).2]
      omega)
  have df := h.df
  have dg := h.dg
  rw [hf,natDegree_mul (mul_ne_zero (pow_ne_zero _ na) nb) (pow_ne_zero _ (ne_zero hd)),
    natDegree_mul (pow_ne_zero _ na) nb,natDegree_pow,natDegree_pow] at df
  rw [hg,natDegree_mul (mul_ne_zero na (pow_ne_zero _ nb)) (pow_ne_zero _ (ne_zero he)),
    natDegree_mul na (pow_ne_zero _ nb),natDegree_pow,natDegree_pow] at dg
  exact ⟨A,B,E,D,⟨ha,hb,he,hd,df,dg⟩,hf,hg⟩

end J2.Octuple380
