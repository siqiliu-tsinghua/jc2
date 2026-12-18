module

public import J2.Twenty345.Pure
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

theorem Patch.other_bound (h : Patch s x m u) (hs : Shape s m 6 0 2 8)
    (ht : t = fibre s (red x) z) (hs' : Shape t m 5 0 0 2) (hu : ¬u ∣ 5) :
    ∃ j ∈ s, m j = 3 ∧ red x j ≠ z ∧ phase s x m j ∣ 5*u^2 := by
  obtain ⟨w,hw,hp,hr⟩ := other_triple hs ht (by rw [hs'.triples]; decide)
  let r := fibre s (red x) w
  have hr' : r ⊆ s := fibre_sub _ _ _
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have h₀ := num_sdiff m (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) 0
  have h₃ := num_sdiff m (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s) 3
  rw [hs.extra,hs'.extra] at h₀
  rw [hs.triples,hs'.triples] at h₃
  have hh₀ := num_sub m hr 0
  have hh₃ := num_sub m hr 3
  have hu' : ¬IsUnit u := fun e => hu e.dvd
  obtain ⟨hc,h₂,he⟩ := six_options hs hr' (h.mass hu' rfl) hp
  change num r m 3 ≤ _ at hh₃
  change num r m 0 ≤ _ at hh₀
  have hs₁ : Shape r m 1 0 2 (num r m 0) :=
    ⟨fun k hk => h.upper k (hr' hk),by omega,h₂,by omega,rfl⟩
  have hs₂ : (25:ℤ) ∣ ∑ i ∈ r, sign m i := h.square hu rfl
  rw [shape_sum hs₁] at hs₂
  norm_num at hs₂
  have hv := shape_card hs₁
  obtain ⟨y,a,d,v,f,hh,p⟩ := h.down rfl hc
  have q := p.single_phase hs₁ (by omega) hi hm
  have he' := (f.factor (z := w) rfl hi hm).dvd
  have hb : size r m = 6 := by have := shape_size hs₁; omega
  rw [hb] at he'
  exact ⟨i,hr' hi,hm,(mem_fibre.mp hi).2.trans_ne hw,he'.trans (div_step (t := r) hh (by omega) q)⟩

theorem Patch.six_deep (h : Patch s x m u) (l : Law s x m B) (hb : B.natDegree ≤ 2)
    (hs : Shape s m 6 0 2 8) (ht : t = fibre s (red x) z)
    (hs' : Shape t m 5 0 0 2) (hu : ¬u ∣ 5) : False := by
  obtain ⟨j,hj,hj',hjz,hjv⟩ := h.other_bound hs ht hs' hu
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
