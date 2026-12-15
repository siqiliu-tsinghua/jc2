module

public import J2.EightCycles.Positions
public import J2.Opposite.Count

/-! # Descent of the residue sum on twenty-four simple roots -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {f L S : Polynomial K}
    {x y z t c : K} {w : K → K}

omit [IsAlgClosed K] in
theorem unit_order (h : Orbits f L 3 0) (hl : masses L = [1,1,1,1,1,1,1,1])
    (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = 1 := by
  have hn : z ≠ 0 := by
    rintro rfl
    rw [root_mem h.full_ne,h.order_zero] at hz
    contradiction
  have ht := (root_mem h.full_ne).mp hz
  rw [h.order hn] at ht ⊢
  exact ⟨hn,by simpa [hl] using (masses_mem L).mpr ⟨_,(root_mem h.ne).mpr ht,rfl⟩⟩

/-- Descend the sum and the squared amplitudes through z ↦ z³. -/
theorem descend (h : Orbits f L 3 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^3 = z^3 → w z = w y)
    (hv : ∀ z ∈ f.roots.toFinset, w z ^ 2 * (eval z (derivative f))^3 = t) :
    ∃ W : K → K, (∑ a ∈ L.roots.toFinset, W a) = 0 ∧
      ∀ a ∈ L.roots.toFinset, W a ^ 2 * weight L a = t/27 := by
  choose p hp using fun a : K => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
  have hm (a : K) (ha : a ∈ L.roots.toFinset) : p a ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots h.ne] at ha
    rw [Multiset.mem_toFinset,mem_roots h.full_ne,IsRoot,h.split,pow_zero,one_mul,expand_eval,hp]
    exact ha
  refine ⟨fun a => w (p a),?_,?_⟩
  · have h₀ : (0:K) ∉ f.roots.toFinset := by rw [root_mem h.full_ne,h.order_zero]; simp
    have hmap (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : z^3 ∈ L.roots.toFinset := by
      obtain ⟨hn,hz⟩ := Finset.mem_erase.mp hz
      rw [root_mem h.ne,← h.order hn]
      exact (root_mem h.full_ne).mp hz
    rw [← Finset.erase_eq_of_notMem h₀,
      ← Finset.sum_fiberwise_of_maps_to (g := fun z : K => z^3) hmap] at hs
    apply mul_left_cancel₀ (by norm_num : (3:K) ≠ 0)
    rw [mul_zero,← hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have he (z : K) (hz : z ∈ (f.roots.toFinset.erase 0).filter fun z => z^3 = a) :
        w z = w (p a) := by
      obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
      exact hc z (Finset.mem_erase.mp hz).2 (p a) (hm a ha) ((hp a).trans hz'.symm)
    rw [Finset.sum_congr rfl he,Finset.sum_const,h.fiber ha,nsmul_eq_mul,Nat.cast_ofNat]
  intro a ha
  have he := hv _ (hm a ha)
  rw [h.split,pow_zero,one_mul,derivative_expand,eval_mul,expand_eval,hp,eval_mul,eval_pow,
    eval_X,eval_natCast] at he
  norm_num at he
  unfold weight
  rw [← he,← show (p a ^ 3)^2 = a^2 from congrArg (·^2) (hp a)]
  ring

theorem impossible (h : Clock 5 3 f S c) (ho : Orbits f L 3 0)
    (hf : f.Monic) (hl : masses L = [1,1,1,1,1,1,1,1]) (ht : t ≠ 0)
    (hs : (∑ z ∈ f.roots.toFinset, w z) = 0)
    (hc : ∀ z ∈ f.roots.toFinset, ∀ y ∈ f.roots.toFinset, y^3 = z^3 → w z = w y)
    (hv : ∀ z ∈ f.roots.toFinset, w z ^ 2 * (eval z (derivative f))^3 = t) : False := by
  obtain ⟨W,hW,hw⟩ := descend ho hs hc hv
  exact nonvanishing h ho hf hl (div_ne_zero ht (by norm_num)) hW hw

end J2.EightCycles
