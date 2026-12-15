module

public import J2.Good.Root

/-! # Algebraic closedness of the residue field of a valuation on an algebraically closed field -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial IsLocalRing

variable {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)

/-- The roots of a monic lift lie in the valuation ring. -/
theorem closed_residue : IsAlgClosed (ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  have hl : p ∈ lifts (residue A) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact residue_surjective _
  obtain ⟨q,hq,hd,hm⟩ := lifts_and_degree_eq_and_monic hl hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map A.subtype)
    (by rw [degree_map_eq_of_injective A.subtype_injective,hd]; exact hi.degree_pos.ne')
  have ht : IsIntegral A x := by
    refine ⟨q,hm,?_⟩
    rwa [IsRoot,eval_map] at hx
  obtain ⟨u,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  have he : q.eval u = 0 := by
    apply A.subtype_injective
    rw [map_zero,← eval_map_apply]
    exact hx
  exact ⟨residue A u,by rw [← hq,eval_map_apply,he,map_zero]⟩

end J2.Good
