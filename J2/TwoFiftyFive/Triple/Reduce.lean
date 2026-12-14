module

public import J2.TwoFiftyFive.Triple.Fibre

/-! # Specialization of the affine seventh-power law inside a fibre -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {K ι : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {a d u : A} {α β c : K}

theorem affine_scale (A : ValuationSubring K) (v w : K) :
    ∃ (e : K) (r l : A), v = e*A.subtype r ∧ w = e*A.subtype l ∧ (r = 1 ∨ l = 1) := by
  rcases le_total (A.valuation v) (A.valuation w) with h|h
  · obtain ⟨r,hr⟩ := (A.valuation_le_iff ..).mp h
    exact ⟨w,r,1,by rw [mul_comm]; exact hr.symm,by simp,.inr rfl⟩
  obtain ⟨l,hl⟩ := (A.valuation_le_iff ..).mp h
  exact ⟨v,1,l,by simp,by rw [mul_comm]; exact hl.symm,.inl rfl⟩

theorem normalized_value {F : Type*} [Field F] {z : ι → F} {r l : F}
    (h : Set.InjOn z t) (ht : 2 ≤ num t m 3) (hn : r = 1 ∨ l = 1) :
    ∃ i ∈ t, m i = 3 ∧ r+l*z i ≠ 0 := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp ht
  obtain ⟨hi,hi'⟩ := mem_fibre.mp hi
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  by_contra! hf
  have ha := hf i hi hi'
  have hb := hf j hj hj'
  have hl : l = 0 := (mul_eq_zero.mp
    (show l*(z i-z j) = 0 by linear_combination ha - hb)).resolve_right
      (sub_ne_zero.mpr (fun e => hij (h hi hj e)))
  simp [hl] at ha
  simp [hl,ha] at hn

theorem Powers.reduce (h : Powers s (A.subtype ∘ x) m α β c)
    (g : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hn : 2 ≤ num t m 3) :
    ∃ r l w, Powers t (red y) m r l w ∧ (β = 0 → l = 0) := by
  obtain ⟨e,r,l,hr,hl,hlr⟩ := affine_scale A (α+β*A.subtype a) (β*A.subtype d)
  have hs : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  let B (i : ι) := (r+l*y i)^7*(outer s t x m (x i)*phase t y m i)
  let k := e^7*A.subtype d^size t m
  have he (i : ι) (hi : i ∈ t) (hm : m i = 3) : k*A.subtype (B i) = c := by
    have ha : α+β*A.subtype (x i) = e*A.subtype (r+l*y i) := by
      rw [g.scale _ hi,map_add,map_mul,map_add,map_mul]
      linear_combination hr + A.subtype (y i)*hl
    have hh := h.eqn i (hs hi) hm
    have hp := phase_scale g hs hi hm
    unfold phase at hp
    rw [Function.comp_apply,ha,phase,← product_map,hp] at hh
    unfold k B phase
    rw [← hh]
    simp only [map_mul,map_pow,mul_pow]
    ring
  have hr' : residue A r = 1 ∨ residue A l = 1 := by
    rcases hlr with h'|h' <;> simp [h']
  obtain ⟨i,hi,hi',hv⟩ := normalized_value g.distinct hn hr'
  have hk := left_ne_zero_of_mul ((he i hi hi').trans_ne h.ne)
  let q := ∏ j ∈ s \ t, (z-red x j)^exponent (m j)
  have hq : q ≠ 0 := by unfold q; rw [ht]; exact outer_ne _ _ _ _
  have same (j : ι) (hj : j ∈ t) :
      residue A (B j) = (residue A r+residue A l*red y j)^7*phase t (red y) m j*q := by
    have hz := (mem_fibre.mp (ht ▸ hj : j ∈ fibre s (red x) z)).2
    unfold B
    rw [map_mul,map_pow,map_add,map_mul,map_mul,outer_same hz,phase,product_map]
    unfold phase red q
    rw [mul_comm _ (weightProduct ..),mul_assoc]
    rfl
  refine ⟨residue A r,residue A l,_,⟨mul_ne_zero (pow_ne_zero 7 hv)
    (phase_ne (m := m) g.distinct hi),fun j hj hm => ?_⟩,fun hb => ?_⟩
  · have hh := A.subtype_injective (mul_left_cancel₀ hk ((he j hj hm).trans (he i hi hi').symm))
    apply mul_right_cancel₀ hq
    rw [← same j hj,← same i hi,hh]
  rw [hb,zero_mul] at hl
  have hz := (mul_eq_zero.mp hl.symm).resolve_left (show e ≠ 0 from
    fun e₀ => hk (by simp [k,e₀]))
  have : l = 0 := A.subtype_injective (hz.trans (map_zero _).symm)
  rw [this,map_zero]

end J2.TwoFiftyFive.Triple
