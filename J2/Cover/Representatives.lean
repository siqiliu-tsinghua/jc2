module

public import J2.GD.Positive.Orbit
public import J2.Opposite.Count
public import J2.Opposite.Masses

/-! # Passing a sum over a cyclic cover to orbit representatives -/

@[expose] public section
noncomputable section
namespace J2.Orbits
open Polynomial GD Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f L : K[X]}
    {n p e : ℕ} {z : K} {w : K → K}

omit [IsAlgClosed K] in
theorem common_order (h : Orbits f L p 0) (hl : ∀ i ∈ masses L, i = n)
    (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = n := by
  have hn : z ≠ 0 := by
    rintro rfl
    rw [root_mem h.full_ne,h.order_zero] at hz
    contradiction
  have ht := (root_mem h.full_ne).mp hz
  rw [h.order hn] at ht ⊢
  exact ⟨hn,hl _ ((masses_mem L).mpr ⟨_,(root_mem h.ne).mpr ht,rfl⟩)⟩

/-- Sum a fiberwise constant function over the nonzero centers.
The origin is kept separate even when it is a multiple root. -/
theorem representatives (h : Orbits f L p e)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^p = z^p → w z = w y) :
    ∃ g : K → K, (∀ a, g a^p = a) ∧ (∀ a ∈ L.roots.toFinset, g a ∈ f.roots.toFinset) ∧
      (∑ z ∈ f.roots.toFinset.erase 0, w z) = p * ∑ a ∈ L.roots.toFinset, w (g a) := by
  choose g hg using fun a : K => IsAlgClosed.exists_pow_nat_eq a h.pp
  have hm (a : K) (ha : a ∈ L.roots.toFinset) : g a ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots h.ne,IsRoot] at ha
    rw [Multiset.mem_toFinset,mem_roots h.full_ne,IsRoot,h.split,eval_mul,expand_eval,hg,ha,mul_zero]
  refine ⟨g,hg,hm,?_⟩
  have hmap (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : z^p ∈ L.roots.toFinset := by
    obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
    rw [root_mem h.ne,← h.order hn]
    exact (root_mem h.full_ne).mp hz
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : K => z^p) hmap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he (z : K) (hz : z ∈ (f.roots.toFinset.erase 0).filter fun z => z^p = a) :
      w z = w (g a) := by
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    exact hc z (Finset.mem_erase.mp hz).2 (g a) (hm a ha) ((hg a).trans hz'.symm)
  rw [Finset.sum_congr rfl he,Finset.sum_const,h.fiber ha,nsmul_eq_mul]

theorem zero_sum (h : Orbits f L p 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^p = z^p → w z = w y) :
    ∃ g : K → K, (∀ a, g a^p = a) ∧ (∀ a ∈ L.roots.toFinset, g a ∈ f.roots.toFinset) ∧
      (∑ a ∈ L.roots.toFinset, w (g a)) = 0 := by
  obtain ⟨g,hg,hm,he⟩ := h.representatives hc
  have h₀ : (0:K) ∉ f.roots.toFinset := by rw [root_mem h.full_ne,h.order_zero]; simp
  rw [Finset.erase_eq_of_notMem h₀,hs] at he
  exact ⟨g,hg,hm,(mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr h.pp.ne')⟩

end J2.Orbits
