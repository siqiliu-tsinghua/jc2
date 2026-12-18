module

public import J2.Twenty345.Balance
public import J2.Twenty345.SevenSites
public import J2.Twenty345.Positive

/-! # The seven-site fibre containing three triples and three doubles -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem Patch.three_doubles (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree = 0)
    (hc : s.card = 16) (he : ∑ i ∈ s, m i = 20)
    (hn : num s m 3 = 4) (h₂ : num s m 2 ≤ 3)
    (hu : ¬ u ∣ 5) (ht : t = fibre s (red x) z) (hs : Shape t m 3 3 0 1) : False := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have low : Shape (s \ t) m 1 0 2 6 := by
    have h₃' := num_sdiff m ht' 3
    have h₂' := num_sdiff m ht' 2
    have h₁' := num_sdiff m ht' 1
    have h₀' := num_sdiff m ht' 0
    rw [hs.triples] at h₃'
    rw [hs.doubles] at h₂'
    rw [hs.singles] at h₁'
    rw [hs.extra] at h₀'
    have := counts h.upper
    exact ⟨fun i hi => h.upper i (Finset.mem_sdiff.mp hi).1,by omega,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hj',_,hjv⟩ := h.low_side hu ht low
  have hc' : t.card = 7 := shape_card hs
  have hp : 0 < num t m 3 := by rw [hs.triples]; decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨y,a,d,v,f,hv,p⟩ := h.down ht (by omega)
  have hd := p.seven hc' (shape_total hs)
  have hw := (l.constant_unit hb).unit (x j)
  have hh := l.associated (ht' hi) hm hj hj'
  have ht₁ := hh.dvd.trans ((associated_unit_mul_left _ _ (hw.pow _)).dvd.trans hjv)
  have hg := (f.factor ht hi hm).dvd'
  rw [show size t m = 22 by have := shape_size hs; omega] at hg
  rw [hc'] at hv
  apply scale_conflict (h.square_scale hu (.inr hc)) hd hv f.ne f.small p.ne
  exact ((mul_dvd_mul_left _ (p.clock_lower hd hi hm)).trans hg).trans
    ((dvd_mul_left _ _).trans ht₁)

theorem Patch.seven_large (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree = 0)
    (hc : s.card = 16) (he : ∑ i ∈ s, m i = 20)
    (hn : num s m 3 = 4) (h₂ : num s m 2 ≤ 3) (h₁ : num s m 1 ≤ 4)
    (hu : ¬ u ∣ 5) (ht : t = fibre s (red x) z) (hc' : t.card = 7)
    (he' : ∑ i ∈ t, m i = 15) : False := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have hd : ∀ i ∈ t, m i ≤ 3 := fun i hi => h.upper i (ht' hi)
  have hh := counts hd
  have h₁' := (num_sub m ht' 1).trans h₁
  have h₂' := (num_sub m ht' 2).trans h₂
  have h₃' := (num_sub m ht' 3).trans hn.le
  by_cases hd' : num t m 2 < num t m 3
  · have hs : Large t m := ⟨by omega,h₃',hd',h₁',by omega,.inl he'⟩
    obtain ⟨y,a,d,v,f,_,p⟩ := h.down ht (by omega)
    obtain ⟨r,E,g,hl⟩ := l.down ht f (by omega)
    obtain ⟨r,hr,_,_,_,_,_,_,_,_,hs',_⟩ := p.minimal hl ((g.degree f.ne).trans hb)
      hs (p.seven hc' he')
    have he'' := shape_card hs'
    have := Finset.card_le_card hr
    omega
  exact h.three_doubles l hb hc he hn h₂ hu ht ⟨hd,by omega,by omega,by omega,by omega⟩

end J2.Twenty345
