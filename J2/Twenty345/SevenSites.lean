module

public import J2.Twenty345.Pure

/-! # The signed weight of a positive seven-site fibre -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem Patch.seven (h : Patch s x m u) (hc : s.card = 7) (he : (∑ i ∈ s, m i) = 15) :
    u ∣ 5 := by
  by_contra hn
  have hp : ∃ z ∈ s.image (red x), 0 < ∑ i ∈ fibre s (red x) z, sign m i := by
    have hh : (∑ z ∈ s.image (red x), ∑ i ∈ fibre s (red x) z, sign m i) =
        ∑ i ∈ s, sign m i :=
      Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem (red x) hi) _
    by_contra! hu
    have hl := Finset.sum_nonpos hu
    rw [hh,sum_signed,hc,he] at hl
    norm_num at hl
  obtain ⟨z,_,hz⟩ := hp
  have hd := h.square hn (z := z) rfl
  have hh := h.spread.small z
  have ht : ∑ i ∈ fibre s (red x) z, m i ≤ (fibre s (red x) z).card*3 := by
    simpa using Finset.sum_le_card_nsmul (fibre s (red x) z) m 3
      (fun i hi => h.upper i (mem_fibre.mp hi).1)
  rw [sum_signed] at hz hd
  rw [hc] at hh
  interval_cases hv : (fibre s (red x) z).card <;> omega

theorem Patch.low_side (h : Patch s x m u) (hu : ¬ u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape (s \ t) m 1 0 2 6) :
    ∃ j ∈ s, m j = 3 ∧ red x j ≠ z ∧ phase s x m j ∣ 5*u^2 := by
  subst t
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num (s \ fibre s (red x) z) m 3 by
    rw [hs.triples]; decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hi,he⟩ := Finset.mem_sdiff.mp hi
  have hn : red x i ≠ z := fun hz => he (mem_fibre.mpr ⟨hi,hz⟩)
  let r := fibre s (red x) (red x i)
  have hr : r ⊆ s \ fibre s (red x) z := by
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
    exact Finset.mem_sdiff.mpr ⟨hj,fun hh => hn (hj'.symm.trans (mem_fibre.mp hh).2)⟩
  have hr' : i ∈ r := mem_fibre.mpr ⟨hi,rfl⟩
  have hp : 0 < num r m 3 := Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨hr',hm⟩⟩
  have h₀ := (num_sub m hr 0).trans hs.extra.le
  have h₁ := (num_sub m hr 1).trans hs.singles.le
  have h₂ := (num_sub m hr 2).trans hs.doubles.le
  have h₃ := (num_sub m hr 3).trans hs.triples.le
  have hr₀ : ∀ j ∈ r, m j ≤ 3 := fun j hj => hs.upper j (hr hj)
  have hh := counts hr₀
  have hh₁ : 5 ∣ ∑ i ∈ r, m i := h.mass (fun e => hu e.dvd) rfl
  have hh₂ : (25:ℤ) ∣ ∑ i ∈ r, sign m i := h.square hu rfl
  rw [sum_signed] at hh₂
  have hs₁ : Shape r m 1 0 2 (num r m 0) := ⟨hr₀,by omega,by omega,by omega,rfl⟩
  have hc : 4 ≤ r.card := by omega
  obtain ⟨y,a,d,v,f,hv,p⟩ := h.down (t := r) (z := red x i) rfl (by omega)
  have q := p.single_phase hs₁ h₀ hr' hm
  have he' := (f.factor (z := red x i) rfl hr' hm).dvd
  rw [show size r m = 6 by have := shape_size hs₁; omega] at he'
  exact ⟨i,hi,hm,hn,he'.trans (div_step hv hc q)⟩

end J2.Twenty345
