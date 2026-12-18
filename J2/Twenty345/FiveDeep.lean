module

public import J2.Twenty345.SevenOutside

/-! # At the second power of five all active sites lie in one class -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

theorem Patch.no_seven (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hs : Five s m) (hc : s.card = 16) (hu : ¬ u ∣ 5)
    (ht : t = fibre s (red x) z) (ht' : t.card = 7) (he : ∑ i ∈ t, m i = 15) : False := by
  have ht₀ : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have h₁ := num_sub m ht₀ 1
  have h₂ := num_sub m ht₀ 2
  have h₃ := num_sub m ht₀ 3
  have hn := hs.triples
  have hℓ := hs.light h.upper
  have ht₁ : ∀ i ∈ t, m i ≤ 3 := fun i hi => h.upper _ (ht₀ hi)
  have hx := counts ht₁
  have hh : num t m 3 = 4 ∨ num t m 3 = 5 := by omega
  obtain ⟨y,a,d,v,f,hv,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,g,l'⟩ := l.down ht f (by omega)
  have hb' := (g.degree f.ne).le.trans hb
  rcases hh with hq|hq
  · have hp := p.four_unit l' hb' (p.seven ht' he) ht' he hq
    have hd : d^6 ∣ 25 := by
      apply dvd_trans _ (h.square_scale hu (.inr hc)).dvd
      rw [hv,ht']
      exact dvd_mul_right _ _
    exact h.outside_seven hu hc hs.total ht ht' he
      (h.seven_log ht ht' f hv p hp (fifth_factor f.ne f.small hd))
  have hf : Shape t m 5 0 0 2 := ⟨ht₁,hq,by omega,by omega,by omega⟩
  have hd := (p.pure l' (by omega) hf (by decide) le_rfl).2
  have := (natDegree_map_le (p := E) (f := residue A)).trans hb'
  omega

theorem Patch.five_flat (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hs : Five s m) (hc : s.card = 16) :
    ∃ t ⊆ s, ∃ y : ι → A, ∃ v E, Patch t y m v ∧ Law t y m E ∧ Five t m ∧
      E.natDegree = B.natDegree ∧ num t m 2 = num s m 2 ∧
      (t.card = 11 ∨ t.card = 16) ∧ v ∣ 5 := by
  by_cases hu : u ∣ 5
  · exact ⟨s,Finset.Subset.refl _,x,u,B,h,l,hs,rfl,rfl,.inr hc,hu⟩
  obtain ⟨z,ht⟩ := h.deep_shape hc hs.total hu
  let t := fibre s (red x) z
  have hd : t ⊆ s := fibre_sub _ _ _
  change (t.card = 7 ∧ (∑ i ∈ t, m i) = 15) ∨ (t.card = 11 ∧ (∑ i ∈ t, m i) = 20) at ht
  rcases ht with ht|ht
  · exact (h.no_seven l hb hs hc hu (t := t) (z := z) rfl ht.1 ht.2).elim
  have hm (k : ℕ) (hk : 0 < k) := same_mass hd (ht.2.trans hs.total.symm) hk
  have ht' : num t m 3 = 5 := (hm 3 (by decide)).trans hs.triples
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down (t := t) (z := z) rfl (by omega)
  obtain ⟨r,E,g,l'⟩ := l.down (t := t) (z := z) rfl f (by omega)
  exact ⟨t,hd,y,v,E,p,l',⟨ht',ht.2⟩,g.degree f.ne,hm 2 (by decide),.inl ht.1,
    p.eleven ht.1 (h.square_scale hu (.inr hc)) he f.small⟩

end J2.Twenty345
