module

public import J2.ClockReduction.Resolve

/-! # Signed configurations attached to a polynomial clock -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f S : Polynomial K}
    {m n : ℕ} {z c : K}

/-- The nodes of the auxiliary polynomial include all roots of the mother
as well as possible extra nodes of multiplicity zero on the mother. -/
theorem clock_value (h : Clock m n f S c) (hz : S.IsRoot z) :
    ((m:K)*f.rootMultiplicity z-n)*(derivative S).eval z = c := by
  by_cases hf : f.IsRoot z
  · exact (h.at_root hf).2
  have he := congrArg (eval z) h.eqn
  simp only [eval_sub,eval_mul,eval_natCast,eval_C,hz.eq_zero,mul_zero,zero_mul] at he
  rw [rootMultiplicity_eq_zero hf,Nat.cast_zero,mul_zero]
  apply mul_right_cancel₀ (show f.eval z ≠ 0 from hf)
  linear_combination he

theorem clock_roots [IsAlgClosed K] (h : Clock m n f S c)
    (hf : f.Monic) (hs : S.Monic) :
    let s := S.roots.toFinset
    s.card = S.natDegree ∧ (∑ z ∈ s, f.rootMultiplicity z) = f.natDegree ∧
    f = ∏ z ∈ s, (X-C z)^f.rootMultiplicity z ∧
    Signed s id (fun z => (m:ℤ)*f.rootMultiplicity z-n) c (C 1) := by
  let s := S.roots.toFinset
  have ht (z : K) (hz : z ∈ s) : S.IsRoot z := by
    simpa [s,mem_roots h.nonzero] using hz
  have ho (z : K) (hz : z ∈ s) : S.rootMultiplicity z = 1 := h.simple (ht z hz)
  have hout (z : K) (hz : z ∉ f.roots.toFinset) : f.rootMultiplicity z = 0 :=
    Nat.eq_zero_of_not_pos (mt (GD.root_mem h.nz).mpr hz)
  have he : S = sites s id := by
    have e := (IsAlgClosed.splits S).eq_prod_roots_of_monic hs
    rw [Finset.prod_multiset_map_count] at e
    simp only [count_roots] at e
    rw [e]
    exact Finset.prod_congr rfl (fun i hi => by rw [ho i hi,pow_one]; rfl)
  refine ⟨(sites_degree s id).symm.trans (congrArg natDegree he.symm),?_,?_,?_⟩
  · rw [← GD.degree_sum,Finset.sum_subset h.support (fun z _ hn => hout z hn)]
  · have e := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
    rw [Finset.prod_multiset_map_count] at e
    simp only [count_roots] at e
    rw [Finset.prod_subset h.support (fun z _ hn => by rw [hout z hn,pow_zero])] at e
    exact e
  intro i hi
  have ev := clock_value h (ht i hi)
  rw [he] at ev
  rw [← sites_derivative id hi,eval_C,mul_one]
  push_cast
  exact ev

theorem clock_input [IsAlgClosed K] (h : Clock m n f S c) (hf : f.Monic)
    (hd : 0 < f.natDegree) (hl : 1 < S.natDegree) :
    ∃ (s : Finset K) (r : K), r ≠ 0 ∧ m*f.natDegree = n*s.card ∧
      f.roots.toFinset ⊆ s ∧ (∑ z ∈ s, f.rootMultiplicity z) = f.natDegree ∧
      f = ∏ z ∈ s, (X-C z)^f.rootMultiplicity z ∧
      Signed s id (fun z => (m:ℤ)*f.rootMultiplicity z-n) r (C 1) := by
  have g : Clock m n f (GD.unitLeading S) (S.leadingCoeff⁻¹*c) := by
    have hn := h.normalize
    simpa only [GD.unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one] using hn
  obtain ⟨hs,he,hf',hu⟩ := clock_roots g hf (GD.unit_monic h.nonzero)
  exact ⟨_,_,g.source,by rw [hs,GD.unit_degree h.nonzero,h.degree hd hl],g.support,he,hf',hu⟩

end J2.ClockReduction
