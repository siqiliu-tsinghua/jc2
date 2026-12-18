module

public import J2.Twenty345.SevenSites
public import J2.Twenty345.SixFlat

/-! # Incompatibility of the two scales when a positive fibre contains five triples -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem Patch.six_deep (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 2)
    (hs : Shape s m 6 0 2 8) (ht : t = fibre s (red x) z)
    (hs' : Shape t m 5 0 0 2) (hu : ¬u ∣ 5) : False := by
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have low : Shape (s \ t) m 1 0 2 6 := by
    refine ⟨fun i hi => h.upper i (Finset.mem_sdiff.mp hi).1,?_,?_,?_,?_⟩
    · have := num_sdiff m ht' 3; rw [hs.triples,hs'.triples] at this; omega
    · have := num_sdiff m ht' 2; rw [hs.doubles,hs'.doubles] at this; omega
    · have := num_sdiff m ht' 1; rw [hs.singles,hs'.singles] at this; omega
    · have := num_sdiff m ht' 0; rw [hs.extra,hs'.extra] at this; omega
  obtain ⟨j,hj,hj',hjz,hjv⟩ := h.low_side hu ht low
  have hc : t.card = 7 := shape_card hs'
  have hp : 0 < num t m 3 := by rw [hs'.triples]; decide
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,g,hl⟩ := l.down ht f hp
  obtain ⟨hv,hg⟩ := p.pure hl ((g.degree f.ne).le.trans hb) hs' (by decide) le_rfl
  obtain ⟨hr,hz⟩ := g.full f.ne f.small l.primitive hl.primitive hb hg
  have ha := (f.center hi).symm.trans (mem_fibre.mp (ht ▸ hi : i ∈ fibre s (red x) z)).2
  have hw : IsUnit (B.eval (x j)) := by
    rw [← residue_ne_zero_iff_isUnit,← eval_map_apply]
    exact hz (red x j) (ha.symm ▸ hjz)
  have hh := l.associated ((ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) hi) hm hj hj'
  have ht' := hh.dvd.trans ((associated_unit_mul_left _ _ (hw.pow _)).dvd.trans hjv)
  have hf : d^2 ∣ B.eval (x i) := by
    rw [g.value f hi]
    exact hr.symm.dvd.trans (dvd_mul_right ..)
  have hg' := (f.factor ht hi hm).symm.dvd
  have hq : size t m = 8 := by have := shape_size hs'; omega
  rw [hq] at hg'
  have hd : d^8*v^2 ∣ phase s x m i := (mul_dvd_mul_left _ (p.clock_lower hv hi hm)).trans hg'
  rw [hc] at he
  apply scale_conflict (h.square_scale hu (.inr (shape_card hs))) hv he f.ne f.small p.ne
  rw [show d^22*v^2 = (d^2)^7*(d^8*v^2) by ring]
  exact (mul_dvd_mul (pow_dvd_pow_of_dvd hf 7) hd).trans ht'

end J2.Twenty345
