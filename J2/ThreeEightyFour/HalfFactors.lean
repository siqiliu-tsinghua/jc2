module

public import J2.ThreeEightyFour.HalfParity

/-! # Cubic powers and seventh powers in the reduced terminal polynomial -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

variable [IsAlgClosed K]

theorem Cubics.factors (q : Cubics f g l A B) :
    (∃ (a : K) (T : K[X]), A = linear a^3 ∧ f = linear a^19*T ∧ T.coeff 0 = 1 ∧
      T.natDegree ≤ 4) ∨
    (∃ T : K[X], T.coeff 0 = 1 ∧ f = A^7*T ∧ 2*A.natDegree+3*T.natDegree ≤ 12 ∧
      T.natDegree ≤ 3 ∧
      (T = B ∨ ∃ a b c : K, B = linear c*(linear a)^2 ∧ T = linear c*(linear b)^2)) := by
  obtain ⟨da,db⟩ := q.bounds
  by_cases cube : ∀ x, 3 ∣ A.rootMultiplicity x
  · obtain ⟨U,hu,ha⟩ := power_of_orders q.a0 3 cube
    rw [ha,natDegree_pow] at da
    have hh (x : K) : 3 ∣ l.rootMultiplicity x := by
      have := (q.orders_at x).1
      have := cube x
      omega
    obtain ⟨T,ht,he⟩ := power_of_orders q.l0 3 hh
    have dh := q.dl
    rw [he,natDegree_pow] at dh
    left
    refine ⟨U.coeff 1,T,by rw [← as_linear hu (by omega),ha],?_,ht,by omega⟩
    rw [← as_linear hu (by omega)]
    apply pow_injective q.f0 (unit_origin_mul (unit_origin_pow hu 19) ht) (by decide : 0 < 3)
    rw [q.left,he,ha]; ring
  obtain ⟨y,hy⟩ := not_forall.mp cube
  have da' (x : K) : A.rootMultiplicity x ≤ 2 := by
    by_contra hn
    apply cube
    intro y
    by_cases hy : x = y
    · subst y
      have := order_le_degree A x
      omega
    have := Cover.two_orders (ne_zero q.a0) hy
    omega
  have h (x : K) : ∃ n : ℕ, l.rootMultiplicity x = (A^2).rootMultiplicity x + 3*n := by
    rw [order_pow (ne_zero q.a0)]
    obtain ⟨hf,hg⟩ := q.orders_at x
    have := da' x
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
  have dt : T.natDegree ≤ 3 := by
    have ho := order_le_degree A y
    omega
  refine .inr ⟨T,ht,pow_injective q.f0 (unit_origin_mul (unit_origin_pow q.a0 7) ht) (m := 3)
    (by decide) ?_,hd,dt,parity q.b0 ht db dt ?_⟩
  · rw [q.left,he]; ring
  intro x
  have hh := (q.orders_at x).2
  rw [he,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (ne_zero q.a0))
    (pow_ne_zero _ (ne_zero ht))),order_pow (ne_zero q.a0),order_pow (ne_zero ht)] at hh
  omega

end J2.ThreeEightyFour.Half
