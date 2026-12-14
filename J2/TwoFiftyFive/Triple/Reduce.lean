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

/-- The seventh-power law with the exterior factors retained, before reduction. -/
def ExactPowers (s t : Finset ι) (x y : ι → A) (m : ι → ℕ) (r l : A) : Prop :=
  ∃ v : A, ∀ i ∈ t, m i = 3 →
    (r+l*y i)^7*(outer s t x m (x i)*phase t y m i) = v

theorem Powers.reduce (h : Powers s (A.subtype ∘ x) m α β c)
    (g : Resolved t x y (sign m) u a d)
    {z : ResidueField A} (ht : t = fibre s (red x) z) (hn : 2 ≤ num t m 3) :
    ∃ (r l : A) (w : ResidueField A), Powers t (red y) m (residue A r) (residue A l) w ∧
      (β = 0 → residue A l = 0) ∧ (r = 1 ∨ l = 1) ∧ ExactPowers s t x y m r l := by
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
  have hh (j : ι) (hj : j ∈ t) (hm : m j = 3) : B j = B i :=
    A.subtype_injective (mul_left_cancel₀ hk ((he j hj hm).trans (he i hi hi').symm))
  refine ⟨r,l,_,⟨mul_ne_zero (pow_ne_zero 7 hv)
    (phase_ne (m := m) g.distinct hi),fun j hj hm => ?_⟩,fun hb => ?_,hlr,B i,hh⟩
  · apply mul_right_cancel₀ hq
    rw [← same j hj,← same i hi,hh j hj hm]
  rw [hb,zero_mul] at hl
  have hz := (mul_eq_zero.mp hl.symm).resolve_left (show e ≠ 0 from
    fun e₀ => hk (by simp [k,e₀]))
  have : l = 0 := A.subtype_injective (hz.trans (map_zero _).symm)
  rw [this,map_zero]

theorem center_resolution [CharP (ResidueField A) 11]
    (hd : Resolved t x y (sign m) u a d) (hn : 2 ≤ num t m 3) (hn' : num t m 3 ≤ 4) :
    ∃ (a' : A) (y' : ι → A), residue A a' = residue A a ∧
      Resolved t x y' (sign m) u a' d ∧
      (sites (fibre t m 3) y').coeff (num t m 3-1) = 0 := by
  let r := fibre t m 3
  have hn₀ : IsUnit (r.card:A) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast,Ne,CharP.cast_eq_zero_iff _ 11]
    change ¬ 11 ∣ num t m 3
    omega
  obtain ⟨q,hq⟩ := hn₀.dvd (a := -(∑ i ∈ r, y i))
  obtain ⟨v,hv,hv'⟩ := hd.signed
  have hx (i : ι) : red (fun j => y j+q) i = red y i + residue A q := map_add _ _ _
  refine ⟨a-d*q,fun j => y j+q,by rw [map_sub,map_mul,hd.small,zero_mul,sub_zero],
    ⟨?_,hd.ne,hd.small,hd.size,?_,v,hv,?_⟩,?_⟩
  · intro i hi
    rw [hd.scale i hi]
    ring
  · intro i hi j hj he
    rw [hx,hx] at he
    exact hd.distinct hi hj (add_right_cancel he)
  · intro i hi
    simpa only [gap,hx,add_sub_add_right_eq_sub,eval_C] using hv' i hi
  change (sites r (fun i => y i+q)).coeff (r.card-1) = 0
  rw [sites,prod_X_sub_C_coeff_card_pred _ _ (show 0 < r.card from lt_of_lt_of_le (by decide) hn),
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← hq,add_neg_cancel,neg_zero]

end J2.TwoFiftyFive.Triple
