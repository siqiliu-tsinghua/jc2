module

public import J2.Twenty345.Large
public import J2.Twenty345.Phase

/-! # Three disjoint divisibility ranges for classes containing a triple site -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} {c : A}

theorem Law.constant_unit (l : Law s x m B) (hb : B.natDegree = 0) : ConstantUnit B := by
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero
    ((natDegree_map_le (p := B) (f := residue A)).trans hb.le))
  exact ⟨_,fun e => l.primitive (by rw [he,e,map_zero]),he⟩

theorem Law.square (l : Law s x m B) (hb : B.natDegree = 0) :
    ∃ c : A, ∀ i ∈ s, m i = 3 → Associated (phase s x m i ^ 2) c := by
  obtain ⟨H,c,hH,_,he⟩ := l.values
  refine ⟨c^2,fun i hi hm => Associated.pow_pow ?_⟩
  rw [← he i hi hm]
  exact Associated.trans (associated_unit_mul_left _ _ (((l.constant_unit hb).unit _).pow _)).symm
    (associated_mul_unit_right _ _ (hH.unit _))

theorem unit_phase (h : Patch s x m u) (hu : IsUnit u) (hi : i ∈ s) : IsUnit (phase s x m i) := by
  rw [← residue_ne_zero_iff_isUnit,phase,product_map]
  exact phase_ne (h.unit_clock hu).1 hi

def Rate (t : Finset ι) (m : ι → ℕ) (u c : A) : Prop :=
  (num t m 1 = 2*num t m 3 ∧ Associated c (u^6)) ∨
  (Shape t m 2 1 2 0 ∧ Associated c (u^7)) ∨
  (num t m 3 ≤ num t m 2 ∧ u^8 ∣ c)

theorem atom_rate (h : Patch t y m v) (hs : Atom t m) (hu : IsUnit v)
    (f : Zoom t x y a d) (he : u = d^(t.card-1)*v) (ht : t = fibre s (red x) z)
    (hp : 0 < num t m 3)
    (hc : ∀ i ∈ s, m i = 3 → Associated (phase s x m i ^ 2) c) :
    Rate t m u c := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have hr := ((f.factor ht hi hm).trans (associated_mul_unit_right _ _ (unit_phase h hu hi)).symm)
  have hh := (hc i ((ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) hi) hm).symm.trans (hr.pow_pow (n := 2))
  rw [← pow_mul] at hh
  have hd (k : ℕ) : Associated (u^k) (d^((t.card-1)*k)) := by
    rw [he,pow_mul]
    exact (associated_mul_unit_right _ _ hu).symm.pow_pow
  unfold Rate
  rcases hs with hs|hs|hs|hs
  · left
    have hx := hd 6
    rw [shape_card hs] at hx
    rw [show size t m = 6 by have := shape_size hs; omega] at hh
    exact ⟨by rw [hs.triples,hs.singles],hh.trans hx.symm⟩
  · right; right
    refine ⟨by rw [hs.triples,hs.doubles],(hd 8).dvd.trans (dvd_trans (pow_dvd_pow _ ?_) hh.dvd')⟩
    rw [shape_card hs]
    have := shape_size hs
    omega
  · right; right
    refine ⟨by rw [hs.triples,hs.doubles]; decide,(hd 8).dvd.trans (dvd_trans (pow_dvd_pow _ ?_) hh.dvd')⟩
    rw [shape_card hs]
    have := shape_size hs
    omega
  · right; left
    have hx := hd 7
    rw [shape_card hs] at hx
    rw [show size t m = 14 by have := shape_size hs; omega] at hh
    exact ⟨hs,hh.trans hx.symm⟩

theorem Patch.rate [CharP (ResidueField A) 5] (h : Patch s x m u) (l : Law s x m B)
    (hb : B.natDegree = 0) (hs : Large s m) (hu : u ∣ 5)
    (hc : ∀ i ∈ s, m i = 3 → Associated (phase s x m i ^ 2) c)
    (ht : t = fibre s (red x) z) (hp : 0 < num t m 3) (hn : ¬ Large t m) :
    Rate t m u c := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have h₃ := (num_sub m ht' 3).trans hs.upper
  have h₁ := (num_sub m ht' 1).trans hs.light
  have h₂ := num_sub m ht' 2
  have hr : 2*num t m 2+num t m 1 ≤ 8 := by
    have hl := num_sub m ht' 1
    have := hs.rest
    omega
  have hm := h.mass (h.large_nonunit l hb hs) ht
  have hh : 1 < t.card := by
    have hx := counts (s := t) (fun j hj => h.upper j (ht' hj))
    by_contra! he
    have h₀ : (∑ i ∈ t, m i) = 3 := by omega
    rw [h₀] at hm
    contradiction
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down ht hh
  obtain ⟨r,E,g,l'⟩ := l.down ht f hp
  obtain ⟨ha,hv⟩ := p.atom l' ((g.degree f.ne).trans hb)
    (five_scale hu he (by omega) f.small h.ne) (h.extra_alone hu ht hh)
    hp h₃ (by have hh := hs.twice; have := hs.upper; omega) h₁ hr hm hn
  exact atom_rate p ha hv f he ht hp hc

end J2.Twenty345
