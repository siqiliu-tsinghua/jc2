module

public import J2.ThreeEightyNine.Quartic.Interpolation
public import J2.Eight351.Column
public import J2.ClockReduction.Input

/-! # From four octuple angle laws to the two values on the signed clock -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open ClockReduction Polynomial Poles Residue

variable {K : Type*} [Field K]

open scoped Classical
open TwoFiftyFive.Triple (num weightProduct eval_amplitude)
open Eight351.Reduction

variable {m : K → ℕ} {s : Finset K}

private theorem weights (hc : s.card = 22) (h0 : (0:K) ∈ s) (hm : m 0 = 1)
    (he : Each s m) (ht : ∑ i ∈ s, m i = 33) (hg : (fibre s m 8).card = 4) :
    Layout s (fibre s m 8) 0 (sign m) := by
  have h₁ := he.total
  rw [ht,num,num,hg] at h₁
  have hz : fibre s m 1 = {0} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_fibre.mpr ⟨h0,hm⟩,?_⟩
    intro i hi
    exact Finset.card_le_one.mp (by omega : (fibre s m 1).card ≤ 1) i hi 0
      (mem_fibre.mpr ⟨h0,hm⟩)
  refine ⟨hc,hg,fun _ h => (mem_fibre.mp h).1,h0,by simp [mem_fibre,hm],
    by simp [sign,hm],?_,?_⟩
  · intro i hi
    simp [sign,(mem_fibre.mp hi).2]
  intro i hi hn hn'
  have h₈ : m i ≠ 8 := fun h => hn' (mem_fibre.mpr ⟨hi,h⟩)
  have h₁ : m i ≠ 1 := by
    intro h
    have h' := mem_fibre.mpr ⟨hi,h⟩
    rw [hz,Finset.mem_singleton] at h'
    exact hn h'
  simp [sign,((he i hi).resolve_right (by tauto))]

private theorem read_phase {i : K} (q : Layout s (fibre s m 8) 0 (sign m))
    (hi : i ∈ fibre s m 8) :
    phase s id m i = i^2 * gap (fibre s m 8) id i ^ 3 := by
  have hf : (fibre s m 8).erase i = (s.erase i).filter (fun j => m j = 8) := by
    ext j
    simp only [Finset.mem_erase,mem_fibre,Finset.mem_filter]
    tauto
  have hz : (0:K) ∈ s.erase i := Finset.mem_erase.mpr
    ⟨fun e => q.outside (e ▸ hi),q.light⟩
  have hp : (∏ j ∈ s.erase i, if j = 0 then i^2 else (1:K)) = i^2 := by
    simp [Finset.prod_ite_eq',hz]
  unfold phase weightProduct gap
  rw [hf,Finset.prod_filter,← Finset.prod_pow,← hp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [id_eq,Function.comp_apply,exponent]
  by_cases h0 : j = 0
  · have h₁ := q.single
    unfold sign at h₁
    subst j
    simp [show m 0 = 1 by omega]
  by_cases h₈ : m j = 8
  · simp [h0,h₈]
  have ho := q.other j (Finset.mem_of_mem_erase hj) h0 (fun h => h₈ (mem_fibre.mp h).2)
  unfold sign at ho
  simp [h0,show m j = 0 by omega]

variable [CharZero K]

private theorem pair_values {t : Finset K} {L : K} {f : K → K} (ht : t.Nonempty)
    (h : ∀ i ∈ t, ∃ k : K, k^2-20*k+343 = 0 ∧ 256*L^3 = 13^3*k*f i) :
    TwoValues t f := by
  let c := 256*L^3 / 13^3
  refine two_of_quad (u:=20*c/343) (v:=-(c^2)/343) ht ?_
  intro i hi
  obtain ⟨k,hk,he⟩ := h i hi
  have hc : c = k*f i := by unfold c; rw [he]; field_simp
  rw [hc]
  field_simp
  linear_combination (f i)^2 * hk

theorem moments [IsAlgClosed K] {P Q : Plane K} {f : K[X]} {J : K}
    (h : Face 2 3 3 2 33 P Q f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : (group f 8).card = 4) {v : K → K} (hn : ∀ i ∈ group f 8, v i ≠ 0)
    (hl : ∀ i ∈ group f 8, Eightfold.Angle.Law (3*J) (J2.amplitude f 8 i) (v i))
    (h₀ : ∑ i ∈ group f 8, v i = 0) (h₁ : ∑ i ∈ group f 8, i*v i = 0) :
    False := by
  obtain ⟨a,b,hab,hv⟩ := interpolate ht hn h₀ h₁
  obtain ⟨S,hS⟩ := h.clock
  have hsd : 1 < S.natDegree := by
    have he : group f 8 ⊆ S.roots.toFinset := (Finset.filter_subset _ _).trans hS.support
    exact lt_of_lt_of_le (by decide : 1 < 4) (ht.ge.trans ((Finset.card_le_card he).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨s,r,hr,he,hs,hmass,hf,hw⟩ := clock_input hS h.monic (by rw [h.degree]; decide) hsd
  let m := fun i => f.rootMultiplicity i
  have hg : fibre s m 8 = group f 8 := by
    ext i
    rw [mem_fibre,mem_group (by decide : 0 < 8)]
    exact ⟨And.right,fun hi => ⟨hs ((GD.root_mem h.monic.ne_zero).mpr (by omega)),hi⟩⟩
  have hj : (0:K) ∈ s := hs ((GD.root_mem h.monic.ne_zero).mpr (by omega))
  rw [h.degree] at he hmass
  have hp : Each s m := by
    intro i _
    unfold m
    specialize hm i
    omega
  have q := weights (by omega : s.card = 22) hj (m:=m) h0 hp hmass (hg ▸ ht)
  refine q.impossible (x:=id) rfl hr hw hab (pair_values (L:=3*J)
    (Finset.card_pos.mp (by rw [q.four]; decide)) ?_)
  intro i hi
  obtain ⟨hi',hm'⟩ := mem_fibre.mp hi
  have he := eval_amplitude hf hi'
  change m i = 8 at hm'
  change J2.amplitude f (m i) i = weightProduct s id m i at he
  rw [hm'] at he
  have hh : i ∈ group f 8 := hg ▸ hi
  obtain ⟨k,hk,heq⟩ := hl i hh
  refine ⟨k,hk,?_⟩
  rw [he,square_phase,read_phase q hi] at heq
  rw [← hg] at hv
  rw [tone,id_eq,← hv i hi,heq]
  ring

end J2.ThreeEightyNine.Quartic
