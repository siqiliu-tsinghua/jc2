module

public import J2.Twenty345.Seven.Heavy

/-! # A constant numerator rules out two different phase valuations -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

theorem shallow (h : Patch s x m u) (hs : Shape s m 5 0 5 6)
    (l : Law s x m B) (hb : B.natDegree = 0) : u ∣ 7 := by
  by_contra hu
  obtain ⟨v,he⟩ := source h (by rw [hs.triples];decide)
  obtain ⟨z,hz,hz',hw⟩ := (cluster hs).locate h
  let t := fibre s (red x) z
  have ht : t ⊆ s := fibre_sub _ _ _
  have hp := ((small hs).sub ht).positive (balanced h hu (small hs) (z := z) rfl)
    (fibre_card hz)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp.1
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have hx : t.card < s.card := h.spread.small z
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (s \ t).card by
    rw [Finset.card_sdiff_of_subset ht];omega)
  obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
  let w := red x j
  have hn : w ≠ z := fun e => hj' (mem_fibre.mpr ⟨hj,e⟩)
  let q := fibre s (red x) w
  have hq : q ⊆ s := fibre_sub _ _ _
  have hp' := ((small hs).sub hq).positive (balanced h hu (small hs) (z := w) rfl)
    (Finset.card_pos.mpr ⟨j,mem_fibre.mpr ⟨hj,rfl⟩⟩)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hp'.1
  obtain ⟨hk,hk'⟩ := mem_fibre.mp hk
  obtain ⟨y,a,d,u',f,hd,p⟩ := h.down (t := q) (z := w) rfl hp'.2
  obtain ⟨v',hv'⟩ := source p hp'.1
  have hv : v = d^(q.card-1)*v' := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul (he.symm.trans_ne h.ne))
    rw [← he,hd,hv',mul_left_comm]
  have hk₀ : v^2 ∣ phase s x m k := by
    rw [hv,mul_pow,← pow_mul]
    have hq' := hw w hn
    change num q m 1 = 2*num q m 0 at hq'
    have := ((small hs).sub hq).size hp'.1
    exact (mul_dvd_mul (pow_dvd_pow _ (by omega))
      ((phase_bound p ((small hs).sub hq) hk hk' hv').2 hq')).trans
        (f.factor (z := w) rfl hk hk').dvd'
  have ha := l.constant_unit hb
  have hv' := l.associated (hq hk) hk' (ht hi) hm
  apply strict h (small hs) hu he (z := z) rfl hz' hi hm
  exact hk₀.trans ((dvd_mul_left _ _).trans (hv'.dvd.trans
    (associated_unit_mul_left _ _ ((ha.unit _).pow 7)).dvd))

end J2.Twenty345.Seven
