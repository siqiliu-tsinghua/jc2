module

public import J2.Good.Dilation

/-! # A common projective scale for a polynomial and extra coordinates -/

@[expose] public section
noncomputable section
open Polynomial IsLocalRing
namespace J2.Good

variable {K : Type*} [Field K]

theorem projective [IsAlgClosed K] (R : ValuationSubring K) {ι : Type*} [Fintype ι]
    {u : ι → K} (hu : ∃ i, u i ≠ 0) (p : Polynomial K) :
    ∃ (d : K) (v : ι → R) (q : Polynomial R), d ≠ 0 ∧
      (∀ i, R.subtype (v i) = u i * d) ∧ q.map R.subtype = C d * p ∧
      ((∃ i, residue R (v i) ≠ 0) ∨ q.map (residue R) ≠ 0) := by
  classical
  let c : ι ⊕ Fin (p.natDegree+1) → K := Sum.elim u (fun i => p.coeff i.val)
  obtain ⟨i,hi⟩ := hu
  obtain ⟨d,hd,hm,j,hj⟩ := weighted R c (fun _ => 1) (fun _ => Nat.one_pos)
    ⟨Sum.inl i,hi⟩
  simp only [pow_one] at hm hj
  let v : ι → R := fun i => ⟨u i * d,hm (.inl i)⟩
  have hq : C d * p ∈ lifts R.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_C_mul,mul_comm]
    refine ⟨⟨p.coeff k * d,?_⟩,rfl⟩
    by_cases h : k < p.natDegree+1
    · exact hm (.inr ⟨k,h⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
      exact R.zero_mem
  obtain ⟨q,he⟩ := hq
  change q.map R.subtype = C d * p at he
  refine ⟨d,v,q,hd,fun _ => rfl,he,?_⟩
  cases j with
  | inl j =>
    left
    exact ⟨j,by rw [show v j = 1 from Subtype.ext hj,map_one]; exact one_ne_zero⟩
  | inr j =>
    right
    have h : q.coeff j.val = 1 := by
      apply R.subtype_injective
      rw [← coeff_map,he,coeff_C_mul,mul_comm,map_one]
      exact hj
    intro ht
    have hw := congrArg (fun a => coeff a j.val) ht
    rw [coeff_map,h,map_one,coeff_zero] at hw
    exact one_ne_zero hw

end J2.Good
