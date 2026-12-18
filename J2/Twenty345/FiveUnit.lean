module

public import J2.Twenty345.Balance
public import J2.Twenty345.P505K0
public import J2.Twenty345.P505K1
public import J2.Twenty345.P513K0
public import J2.Twenty345.P513K1
public import J2.Twenty345.P521K0
public import J2.Twenty345.P521K1

/-! # Five triples and a numerator of degree at most one -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

structure Five (s : Finset ι) (m : ι → ℕ) : Prop where
  triples : num s m 3 = 5
  total : (∑ i ∈ s, m i) = 20

theorem Five.light (f : Five s m) (h : ∀ i ∈ s, m i ≤ 3) :
    2*num s m 2+num s m 1 = 5 := by
  have := counts h
  obtain ⟨_,_⟩ := f
  omega

namespace Patch
variable (h : Patch s x m u) (l : Law s x m B)
include h l

set_option synthInstance.maxSize 512 in
theorem five_nonunit (f : Five s m) (hb : B.natDegree ≤ 1) : ¬IsUnit u := by
  intro hu
  have hg : num s m 0 = 0 := by
    by_contra hn
    exact low_five A (isUnit_of_dvd_unit (h.five_dvd (Nat.pos_of_ne_zero hn)) hu)
  have hx := f.light h.upper
  obtain ⟨_,_,p⟩ := h.separated l hu (by rw [f.triples];omega)
  have he : (B.map (residue A)).natDegree = 0 ∨ (B.map (residue A)).natDegree = 1 := by
    have := (natDegree_map_le (p := B) (f := residue A)).trans hb
    omega
  rcases (show num s m 2 = 0 ∨ num s m 2 = 1 ∨ num s m 2 = 2 by omega) with h₂|h₂|h₂
  · have hs : Shape s m 5 0 5 0 := ⟨h.upper,f.triples,h₂,by omega,hg⟩
    obtain ⟨_,_,_,_,hc⟩ := p.tile hs (by decide) (by decide)
    rcases he with he|he <;> rw [he] at hc
    · exact P505K0.impossible hc
    exact P505K1.impossible hc
  · have hs : Shape s m 5 1 3 0 := ⟨h.upper,f.triples,h₂,by omega,hg⟩
    obtain ⟨_,_,_,_,hc⟩ := p.tile hs (by decide) (by decide)
    rcases he with he|he <;> rw [he] at hc
    · exact P513K0.impossible hc
    exact P513K1.impossible hc
  · have hs : Shape s m 5 2 1 0 := ⟨h.upper,f.triples,h₂,by omega,hg⟩
    obtain ⟨_,_,_,_,hc⟩ := p.tile hs (by decide) (by decide)
    rcases he with he|he <;> rw [he] at hc
    · exact P521K0.impossible hc
    exact P521K1.impossible hc

theorem no_three (hb : B.natDegree ≤ 1) (hu : u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape t m 3 0 1 0) : False := by
  have hc := shape_card hs
  obtain ⟨y,a,d,v,f,hv,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,g,l'⟩ := l.down ht f (by rw [hs.triples]; decide)
  have he := (g.degree f.ne).le.trans hb
  have hd := p.three_separate l' hs (p.small_unit (by omega)
    (five_scale hu hv (by omega) f.small h.ne)) (by omega)
  have := (natDegree_map_le (p := E) (f := residue A)).trans he
  omega

end Patch

theorem dense_fibre {F : Type*} {w : ι → F}
    (h : (∑ i ∈ s, m i) < 5*num s m 3) :
    ∃ z, (∑ i ∈ fibre s w z, m i) < 5*num (fibre s w z) m 3 := by
  by_contra! hn
  apply h.not_ge
  rw [← num_sum s m w 3,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun z (_ : z ∈ s.image w) => hn z)).trans_eq
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem w hi) m)

end J2.Twenty345
