module

public import J2.UnitGap.P2042
public import J2.UnitGap.P2123
public import J2.UnitGap.P3014
public import J2.UnitGap.P3014Linear
public import J2.ClockReduction.Good

/-! # Specializing the three possible ten-degree profiles in characteristic twenty-three -/

@[expose] public section
noncomputable section
namespace J2.UnitGap
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple

open scoped Classical

variable {K F ι : Type*} [Field K] [Field F] {A : ValuationSubring K}
    {s t : Finset ι} {m : ι → ℕ} {x : ι → A} {v : ι → K} {a b c u : K}

theorem specialize (h : Powers s (A.subtype ∘ x) m a b c)
    (hi : Set.InjOn (red x) s) (hn : 2 ≤ num s m 3) :
    ∃ r l w : ResidueField A, Powers s (red x) m r l w ∧ (b = 0 → l = 0) := by
  obtain ⟨e,r,l,ha,hb,hlr⟩ := affine_scale A a b
  let B (i : ι) := (r+l*x i)^7*phase s x m i
  have he (i : ι) (hi : i ∈ s) (hm : m i = 3) : e^7*A.subtype (B i) = c := by
    rw [← h.eqn i hi hm,ha,hb]
    simp only [Function.comp_apply,B,map_mul,map_pow,map_add,phase,product_map]
    ring
  have hr : residue A r = 1 ∨ residue A l = 1 := by
    rcases hlr with h'|h' <;> simp [h']
  obtain ⟨i,h₁,h₂,h₃⟩ := normalized_value hi hn hr
  have hk := left_ne_zero_of_mul ((he i h₁ h₂).trans_ne h.ne)
  have hh (j : ι) (hj : j ∈ s) (hm : m j = 3) : B j = B i :=
    A.subtype_injective (mul_left_cancel₀ hk ((he j hj hm).trans (he i h₁ h₂).symm))
  have hv (j : ι) : residue A (B j) =
      (residue A r+residue A l*red x j)^7*phase s (red x) m j := by
    simp only [B,red,phase,map_mul,map_pow,map_add,product_map,Function.comp_apply]
  refine ⟨residue A r,residue A l,residue A (B i),⟨?_,?_⟩,?_⟩
  · rw [hv]; exact mul_ne_zero (pow_ne_zero _ h₃) (phase_ne hi h₁)
  · intro j hj hm; rw [← hv,hh j hj hm]
  intro h₀
  rw [h₀] at hb
  have hz := (mul_eq_zero.mp hb.symm).resolve_left (show e ≠ 0 from
    fun e₀ => hk (by simp [e₀]))
  have : l = 0 := A.subtype_injective (hz.trans (map_zero _).symm)
  rw [this,map_zero]

structure Ten (s : Finset ι) (m : ι → ℕ) : Prop where
  count : s.card = 8
  total : (∑ i ∈ s, m i) = 10
  upper : ∀ i ∈ s, m i ≤ 3
  simple : 0 < num s m 1
  triple : 2 ≤ num s m 3

theorem Ten.bound (h : Ten s m) (t : Finset ι) (ht : t ⊆ s) :
    (∑ i ∈ t, sign m i).natAbs < 23 := by
  have hm (v : Finset ι) (hv : v ⊆ s) : ∑ i ∈ v, m i ≤ 3*v.card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := v) (fun i hi => h.upper i (hv hi))
  have h₁ := hm _ ht
  have h₂ := hm _ (Finset.sdiff_subset (s := s) (t := t))
  have h₃ := Finset.sum_sdiff ht (f := m)
  rw [h.total] at h₃
  rw [Finset.card_sdiff_of_subset ht,h.count] at h₂
  have hh := (Finset.card_le_card ht).trans_eq h.count
  rw [sum_signed]
  omega

theorem Ten.classify (h : Ten s m) :
    Shape s m 2 0 4 2 ∨ Shape s m 2 1 2 3 ∨ Shape s m 3 0 1 4 := by
  obtain ⟨a,b⟩ := counts h.upper
  rw [h.count] at a
  rw [h.total] at b
  have := h.triple
  have := h.simple
  rcases (show num s m 3 = 2 ∧ num s m 2 = 0 ∨ num s m 3 = 2 ∧ num s m 2 = 1 ∨
      num s m 3 = 3 by omega) with h₁|h₁|h₁
  · exact .inl ⟨h.upper,by omega,by omega,by omega,by omega⟩
  · exact .inr (.inl ⟨h.upper,by omega,by omega,by omega,by omega⟩)
  exact .inr (.inr ⟨h.upper,by omega,by omega,by omega,by omega⟩)

theorem Ten.reduce [CharZero K] (h : Ten s m) (A : ValuationSubring K)
    [CharP (ResidueField A) 23] (hs : Signed s v (sign m) u (C 1)) (hu : u ≠ 0)
    (hp : Powers s v m a b c) :
    ∃ (x : ι → ResidueField A) (r l w t : ResidueField A),
      PointSystem s x m r l w t ∧ (b = 0 → l = 0) := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨y,t,d,r,hd,he,hr,hi,hv⟩ :=
    hs.good hu A (p := 23) (by rw [h.count]; decide) (by rw [h.count]; decide) h.bound
  obtain ⟨c',hw⟩ := hp.affine (y := A.subtype ∘ y) t d hd he
  obtain ⟨α,β,w,hw',hb⟩ := specialize hw hi h.triple
  exact ⟨_,_,_,_,_,⟨hi,hv,hr,hw'⟩,fun h₀ => hb (by rw [h₀,zero_mul])⟩

theorem Ten.impossible [CharZero K] (h : Ten s m)
    (hs : Signed s v (sign m) u (C 1)) (hu : u ≠ 0)
    (hp : Powers s v m a b c) (hb : num s m 3 = 2 → b = 0) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 23)
  obtain ⟨x,r,l,w,t,g,hl⟩ := h.reduce A hs hu hp
  rcases h.classify with he|he|he <;>
    obtain ⟨q,r',w',p,he',hv⟩ := g.system he (by decide)
      (by rw [Ne,CharP.cast_eq_zero_iff _ 23]; decide)
  · rw [he'.mpr (hl (hb he.triples))] at hv
    exact P2042.impossible hv
  · rw [he'.mpr (hl (hb he.triples))] at hv
    exact P2123.impossible hv
  cases p
  · exact P3014.impossible hv
  exact P3014Linear.impossible hv

end J2.UnitGap
