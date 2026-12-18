module

public import J2.Twenty345.FiveDeep

/-! # Incompatible phases when only four triples lie in the dense fibre -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

theorem Patch.four_phase (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hu : u ∣ 5) (ht : t = fibre s (red x) z) (hs : Shape t m 4 0 3 0)
    (hi : i ∈ s) (hm : m i = 3) (hz : red x i ≠ z) :
    Associated (phase s x m i ^ 3) (u^11) := by
  have hc : t.card = 7 := shape_card hs
  have hp : 0 < num t m 3 := by rw [hs.triples];decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down ht (by omega)
  obtain ⟨r,E,g,hl⟩ := l.down ht f hp
  have hv' : v ∣ 5 := by apply dvd_trans _ hu; rw [he];exact dvd_mul_left _ _
  have hd := (g.degree f.ne).le.trans hb
  have hv := p.four_unit hl hd hv' hc (shape_total hs) hs.triples
  obtain ⟨hg,hw⟩ := p.four_linear hl hd hs hv
  obtain ⟨hr,hz'⟩ := g.full f.ne f.small l.primitive hl.primitive hb hg
  rw [pow_one] at hr
  have ha := (f.center hj).symm.trans (mem_fibre.mp (ht ▸ hj : j ∈ fibre s (red x) z)).2
  have hi' : IsUnit (B.eval (x i)) := by
    rw [← residue_ne_zero_iff_isUnit,← eval_map_apply]
    exact hz' (red x i) (ha.symm ▸ hz)
  have he' : Associated (B.eval (x j)) d := by
    rw [g.value f hj]
    exact (associated_mul_unit_right _ _ (hw j hj hj')).symm.trans hr
  have hh := (f.factor ht hj hj').trans (associated_mul_unit_right _ _ (unit_phase p hv hj)).symm
  rw [show size t m = 15 by have := shape_size hs; omega] at hh
  have hl' := (associated_unit_mul_left (phase s x m i) _ (hi'.pow 7)).symm.trans
    ((l.associated hi hm ((ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) hj) hj').trans
      (Associated.mul_mul he'.pow_pow hh))
  rw [he,hc]
  apply (hl'.pow_pow (n := 3)).trans
  rw [show (d^7*d^15)^3 = (d^(7-1))^11 by ring]
  exact (associated_mul_unit_right _ _ hv).pow_pow

theorem Patch.one_phase (h : Patch s x m u) (hu : u ∣ 5)
    (ht : t = fibre s (red x) z) (hs : Shape t m 1 1 0 0 ∨ Shape t m 1 0 2 0)
    (hi : i ∈ t) (hm : m i = 3) :
    Associated (phase s x m i) (u^6) ∨ Associated (phase s x m i) (u^3) := by
  have hc : t.card = 2 ∨ t.card = 3 := hs.imp shape_card shape_card
  obtain ⟨y,a,d,v,f,he,p⟩ := h.down ht (by omega)
  have hv := p.small_unit (by omega) (five_scale hu he (by omega) f.small h.ne)
  have hh := (f.factor ht hi hm).trans (associated_mul_unit_right _ _ (unit_phase p hv hi)).symm
  rw [he]
  rcases hs with hs|hs
  · left
    apply hh.trans
    rw [show size t m = (t.card-1)*6 by have := shape_size hs;rw [shape_card hs];omega,pow_mul]
    exact (associated_mul_unit_right _ _ hv).pow_pow
  right
  apply hh.trans
  rw [show size t m = (t.card-1)*3 by have := shape_size hs;rw [shape_card hs];omega,pow_mul]
  exact (associated_mul_unit_right _ _ hv).pow_pow

theorem Patch.no_four (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 1)
    (hu : u ∣ 5) (hs : Five s m) (ht : t = fibre s (red x) z) (hf : Shape t m 4 0 3 0) :
    False := by
  have hn := h.five_nonunit l hs hb
  have ht' : t ⊆ s := ht.symm ▸ fibre_sub _ _ _
  have hp := num_sdiff m ht' 3
  rw [hs.triples,hf.triples] at hp
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < num (s \ t) m 3)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  obtain ⟨hi,he⟩ := Finset.mem_sdiff.mp hi
  have hz : red x i ≠ z := fun e => he (ht.symm ▸ mem_fibre.mpr ⟨hi,e⟩)
  have hw := h.four_phase l hb hu ht hf hi hm hz
  let q := fibre s (red x) (red x i)
  have hq : q ⊆ s \ t := other_subset hz.symm ht
  have hq' : i ∈ q := mem_fibre.mpr ⟨hi,rfl⟩
  have h₃ : num q m 3 = 1 := by
    have h₃ := num_sub m hq 3
    have : 0 < num q m 3 := Finset.card_pos.mpr ⟨i,mem_fibre.mpr ⟨hq',hm⟩⟩
    omega
  have ht₁ := Finset.sum_sdiff ht' (f := m)
  rw [hs.total,shape_total hf] at ht₁
  have hk := Finset.sum_le_sum_of_subset (f := m) hq
  have hd : 5 ∣ ∑ j ∈ q, m j := h.mass hn rfl
  have hx : ∀ j ∈ q, m j ≤ 3 := fun j hj => h.upper j (mem_fibre.mp hj).1
  have := counts hx
  have hg := h.extra_alone hu (z := red x i) (t := q) rfl (by omega)
  have hf' : Shape q m 1 1 0 0 ∨ Shape q m 1 0 2 0 := by
    simp only [fits hx hg];omega
  rcases h.one_phase hu (t := q) (z := red x i) rfl hf' hq' hm with hh|hh
  · have hv := (hh.symm.pow_pow.trans hw).dvd
    rw [← pow_mul,pow_dvd_pow_iff h.ne hn] at hv
    contradiction
  have hv := (hw.symm.trans hh.pow_pow).dvd
  rw [← pow_mul,pow_dvd_pow_iff h.ne hn] at hv
  contradiction

end J2.Twenty345
