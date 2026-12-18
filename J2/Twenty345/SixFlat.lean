module

public import J2.Twenty345.Pairs

/-! # Excluding six triple sites at any scale dividing five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

theorem six_options (h : Shape s m 6 0 2 g) (ht : t ⊆ s)
    (hm : 5 ∣ ∑ i ∈ t, m i) (hp : 0 < num t m 3) :
    1 < t.card ∧ num t m 2 = 0 ∧
    (num t m 3 = 1 ∧ num t m 1 = 2 ∨ num t m 3 = 3 ∧ num t m 1 = 1 ∨
      num t m 3 = 5 ∧ num t m 1 = 0 ∨ num t m 3 = 6 ∧ num t m 1 = 2) := by
  have hx := counts (s := t) (fun i hi => h.upper i (ht hi))
  have h₁ := (num_sub m ht 1).trans h.singles.le
  have h₂ := (num_sub m ht 2).trans h.doubles.le
  have h₃ := (num_sub m ht 3).trans h.triples.le
  interval_cases he : num t m 3 <;> omega

omit [CharP (ResidueField A) 5] in
theorem other_triple (h : Shape s m 6 0 2 g) (ht : t = fibre s (red x) z)
    (hp : num t m 3 < 6) :
    ∃ w : ResidueField A, w ≠ z ∧ 0 < num (fibre s (red x) w) m 3 ∧
      fibre s (red x) w ⊆ s \ t := by
  subst t
  have hh := num_sdiff m (fibre_sub s (red x) z) 3
  rw [h.triples] at hh
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < num (s \ fibre s (red x) z) m 3)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hi,he⟩ := Finset.mem_sdiff.mp hi
  have hn : red x i ≠ z := fun hz => he (mem_fibre.mpr ⟨hi,hz⟩)
  refine ⟨red x i,hn,Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hm⟩⟩,?_⟩
  intro j hj
  obtain ⟨hj,he⟩ := mem_fibre.mp hj
  exact Finset.mem_sdiff.mpr ⟨hj,fun hv => hn (he.symm.trans (mem_fibre.mp hv).2)⟩

namespace Patch
variable (h : Patch s x m u) (l : Law s x m B)
include h l

theorem six_pair (hs : Shape s m 6 0 2 g) (hb : B.natDegree ≤ 2) (hu : u ∣ 5)
    (hn : ¬ IsUnit u) (ht : t = fibre s (red x) z) (hp : 0 < num t m 3)
    (hl : num t m 3 < 6) : False := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  obtain ⟨w,hw,hp',hr⟩ := other_triple hs ht hl
  let r := fibre s (red x) w
  have hr' : r ⊆ s := fibre_sub _ _ _
  obtain ⟨hc,h₂,hx⟩ := six_options hs ht' (h.mass hn ht) hp
  obtain ⟨hc',h₂',hy⟩ := six_options hs hr' (h.mass hn rfl) hp'
  have hg := h.extra_alone hu ht hc
  have hg' := h.extra_alone hu rfl hc'
  have hk := (num_sub m hr 1)
  have hm := (num_sub m hr 3)
  have hk' := num_sdiff m ht' 1
  have hm' := num_sdiff m ht' 3
  rw [hs.singles] at hk'
  rw [hs.triples] at hm'
  have ht₀ : ∀ i ∈ t, m i ≤ 3 := fun i hi => h.upper i (ht' hi)
  have hr₀ : ∀ i ∈ r, m i ≤ 3 := fun i hi => h.upper i (hr' hi)
  unfold r at hy
  rcases hx with hx|hx|hx|hx
  · exact h.five_one l hb hu (z := w) rfl ⟨hr₀,by omega,h₂',by omega,hg'⟩ ht hp hg (by omega)
  · exact (h.three l hb hu ht ⟨ht₀,hx.1,h₂,hx.2,hg⟩).2 w hw
      (h.three l hb hu (z := w) rfl ⟨hr₀,by omega,h₂',by omega,hg'⟩).1
  · exact h.five_one l hb hu ht ⟨ht₀,hx.1,h₂,hx.2,hg⟩ (w := w) rfl hp' hg' (by omega)
  omega

theorem six_flat (hs : Shape s m 6 0 2 g) (hb : B.natDegree ≤ 2) (hu : u ∣ 5) : False := by
  induction g using Nat.strong_induction_on generalizing s x u B with
  | h g ih =>
  by_cases hv : IsUnit u
  · have hg : g = 0 := by
      by_contra hn
      exact low_five A (isUnit_of_dvd_unit (h.five_dvd (by rw [hs.extra]; omega)) hv)
    subst g
    exact h.six_separate l hs hv hb
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num s m 3 by rw [hs.triples]; decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  let t := fibre s (red x) (red x i)
  have ht : t ⊆ s := fibre_sub _ _ _
  have hp : 0 < num t m 3 := Finset.card_pos.mpr
    ⟨i,mem_fibre.mpr ⟨mem_fibre.mpr ⟨hi,rfl⟩,hm⟩⟩
  obtain ⟨hc,h₂,hx⟩ := six_options hs ht (h.mass hv rfl) hp
  by_cases hl : num t m 3 < 6
  · exact h.six_pair l hs hb hu hv rfl hp hl
  have ht' : Shape t m 6 0 2 0 :=
    ⟨fun j hj => h.upper j (ht hj),by omega,h₂,by omega,h.extra_alone hu rfl hc⟩
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down rfl hc
  obtain ⟨r,E,hl,l'⟩ := l.down rfl f hp
  have hv' : v ∣ u := by rw [he];exact dvd_mul_left _ _
  have htlt : t.card < s.card := h.spread.small _
  have hc₀ := shape_card hs
  have hc₁ := shape_card ht'
  exact ih 0 (by omega) p l' ht' ((hl.degree f.ne).le.trans hb) (hv'.trans hu)

end Patch

end J2.Twenty345
