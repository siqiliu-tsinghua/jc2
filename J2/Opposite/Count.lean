module

public import J2.GD.Count
public import J2.Opposite.Orbits

/-! # Counting the p conjugates of each nonzero root -/

@[expose] public section
noncomputable section
open Polynomial
open scoped Classical
namespace J2
open GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {f L : Polynomial K} {a : K} {p e : ℕ}

theorem fiber_card (hp : 0 < p) (ha : a ≠ 0) :
    (X^p-C a).roots.toFinset.card = p := by
  have he (z : K) (hz : z ∈ (X^p-C a).roots.toFinset) :
      (X^p-C a).rootMultiplicity z = 1 := by
    rw [Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero hp a),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hz
    have hn : z ≠ 0 := by intro he; rw [he,zero_pow hp.ne'] at hz; exact ha hz.symm
    have hh := order_comp_pow (X_sub_C_ne_zero a) hn hp
    rw [sub_comp,X_comp,C_comp,hz,rootMultiplicity_X_sub_C,ite_eq_left rfl] at hh
    exact hh
  have hd := degree_sum (X^p-C a)
  rwa [Finset.sum_const_nat he,mul_one,natDegree_X_pow_sub_C] at hd

namespace Orbits

theorem fiber (h : Orbits f L p e) (ha : a ∈ L.roots.toFinset) :
    ((f.roots.toFinset.erase 0).filter fun z => z^p = a).card = p := by
  have hn : a ≠ 0 := by
    rw [Multiset.mem_toFinset,mem_roots h.ne] at ha
    intro he; subst a; exact h.nz ha
  have he : ((f.roots.toFinset.erase 0).filter fun z => z^p = a) =
      (X^p-C a).roots.toFinset := by
    ext z
    rw [Finset.mem_filter,Finset.mem_erase,Multiset.mem_toFinset,
      Multiset.mem_toFinset,mem_roots (X_pow_sub_C_ne_zero h.pp a),
      IsRoot,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    refine ⟨fun h => h.2,fun hz => ⟨⟨?_,?_⟩,hz⟩⟩
    · intro he; rw [he,zero_pow h.pp.ne'] at hz; exact hn hz.symm
    · rw [Multiset.mem_toFinset,mem_roots h.ne] at ha
      rw [mem_roots h.full_ne,IsRoot,h.split,eval_mul,expand_eval,hz,
        show L.eval a = 0 from ha,mul_zero]
  rw [he,fiber_card h.pp hn]

theorem sum (h : Orbits f L p e) (φ : ℕ → ℕ) (h₀ : φ 0 = 0) :
    (∑ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z)) =
      φ (f.rootMultiplicity 0) + p * ∑ a ∈ L.roots.toFinset, φ (L.rootMultiplicity a) := by
  have hm (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : z^p ∈ L.roots.toFinset := by
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
    rw [root_mem h.ne,← h.order hn]
    exact (root_mem h.full_ne).mp hz
  have he : (∑ z ∈ f.roots.toFinset.erase 0, φ (f.rootMultiplicity z)) =
      p * ∑ a ∈ L.roots.toFinset, φ (L.rootMultiplicity a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : K => z^p) hm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have heq (z : K) (hz : z ∈ (f.roots.toFinset.erase 0).filter fun z => z^p = a) :
        φ (f.rootMultiplicity z) = φ (L.rootMultiplicity a) := by
      obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hz
      rw [h.order (Finset.mem_erase.mp hz).1,hp]
    rw [Finset.sum_const_nat heq,h.fiber ha]
  rw [← he]
  by_cases hz : 0 ∈ f.roots.toFinset
  · exact (Finset.add_sum_erase _ _ hz).symm
  rw [Finset.erase_eq_of_notMem hz]
  rw [root_mem h.full_ne] at hz
  rw [Nat.eq_zero_of_not_pos hz,h₀,zero_add]

theorem count {m n : ℕ} {N D : Polynomial K} {c : K}
    (h : Orbits f L p e) (hc : Negative m n f N D c) :
    fractional m n (f.rootMultiplicity 0) +
      p*(∑ z ∈ L.roots.toFinset, fractional m n (L.rootMultiplicity z)) ≤
    m*f.rootMultiplicity 0/n + p*(∑ z ∈ L.roots.toFinset, m*L.rootMultiplicity z/n)+1 := by
  have he := hc.count
  rwa [h.sum (fractional m n) (fractional_zero _ _),
    h.sum (fun x => m*x/n) (by simp)] at he

end Orbits
end J2
