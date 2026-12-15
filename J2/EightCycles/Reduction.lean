module

public import J2.EightCycles.Place

/-! # Reduction of the signed residue sum without collisions of roots -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial Good IsLocalRing

variable {K ι : Type*} [Field K] {A : ValuationSubring K}
    {M : Polynomial K} {F : Polynomial (ResidueField A)} {u v : K}
    {x y : ResidueField A} {s : Finset ι} {a b : ι → K}

def weight {E : Type*} [Field E] (M : E[X]) (z : E) := z^2*(derivative M).eval z^3

theorem reduce_root (h : RedPoly A M F) (hm : M.Monic) (hu : M.IsRoot u) :
    ∃ x, Red A u x ∧ F.IsRoot x := by
  have hi : IsIntegral A u := by
    obtain ⟨T,hT,_⟩ := h
    refine ⟨T,(Function.Injective.monic_map_iff A.subtype_injective).mpr (hT.symm ▸ hm),?_⟩
    rw [← eval_map]
    change (T.map A.subtype).eval u = 0
    rw [hT]
    exact hu
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hv : Red A u (residue A w) := ⟨_,hw,rfl⟩
  exact ⟨_,hv,(h.eval hv).of_eq_zero hu⟩

theorem apart (h : RedPoly A M F) (hu : M.IsRoot u) (hv : M.IsRoot v)
    (ha : Red A u x) (hb : Red A v x) (hd : weight F x ≠ 0) : u = v := by
  by_contra hn
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn))
  have hh := hc.mul_dvd (dvd_iff_isRoot.mpr hu) (dvd_iff_isRoot.mpr hv)
  obtain ⟨T,ht⟩ := (((RedPoly.var A).sub ha.const).mul ((RedPoly.var A).sub hb.const)).dvd h
    ((monic_X_sub_C _).mul (monic_X_sub_C _)) hh
  exact hd (by simp [weight,ht,derivative_mul])

theorem reduce_weight (h : RedPoly A M F) (ha : Red A u x) (hd : weight F x ≠ 0)
    (he : v^2*weight M u = 1) : ∃ y, Red A v y ∧ y^2*weight F x = 1 := by
  have hw : Red A (weight M u) (weight F x) := (ha.pow 2).mul ((h.deriv.eval ha).pow 3)
  have hv : Red A (v^2) (weight F x)⁻¹ :=
    (Red.one A).solve hw hd ((mul_comm ..).trans he) (mul_inv_cancel₀ hd)
  obtain ⟨y,hy,he⟩ := hv.root (by decide)
  exact ⟨y,hy,by rw [he,inv_mul_cancel₀ hd]⟩

theorem specialize (h : RedPoly A M F) (hm : M.Monic)
    (hd : ∀ z, F.IsRoot z → weight F z ≠ 0)
    (ha : ∀ i ∈ s, M.IsRoot (a i)) (hi : Set.InjOn a s)
    (hb : ∀ i ∈ s, b i^2*weight M (a i) = 1) (hs : ∑ i ∈ s, b i = 0) :
    ∃ c d : ι → ResidueField A, Set.InjOn c s ∧
      (∀ i ∈ s, F.IsRoot (c i)) ∧ (∀ i ∈ s, d i^2*weight F (c i) = 1) ∧
        ∑ i ∈ s, d i = 0 := by
  classical
  choose! c hc hc' using fun i hi => reduce_root h hm (ha i hi)
  choose! d hd' he using fun i hi =>
    reduce_weight h (hc i hi) (hd _ (hc' i hi)) (hb i hi)
  refine ⟨c,d,?_,hc',he,?_⟩
  · intro i hi' j hj' he
    exact hi hi' hj' (apart h (ha i hi') (ha j hj') (hc i hi')
      (by rw [he]; exact hc j hj') (hd _ (hc' i hi')))
  have hr : Red A (∑ i ∈ s, b i) (∑ i ∈ s, d i) := by
    clear * - hd'
    induction s using Finset.induction_on with
    | empty => simpa using Red.zero A
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (hd' _ (Finset.mem_insert_self ..)).add (ih fun j hj =>
        hd' _ (Finset.mem_insert_of_mem hj))
  exact hr.of_eq_zero hs

end J2.EightCycles
