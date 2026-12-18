module

public import J2.Twenty345.Seven.Weight

/-! # A phase divisor, with equality on the zero-charge fibres -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

omit [CharP (ResidueField A) 7] in
theorem unit_gap (h : Patch s x m u) (hu : u ∣ 7) (hi : i ∈ s) (hm : m i = 3) :
    IsUnit (gap s x i) := by
  have he := associated h hi hm
  have hn : (7:A) ≠ 0 := left_ne_zero_of_mul (he.ne_zero_iff.mpr h.ne)
  exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hn).mp
    (by rw [mul_one];exact he.dvd.trans hu))

omit [CharP (ResidueField A) 7] in
theorem unit_at (h : Patch s x m u) (hu : u ∣ 7) (hi : i ∈ s) (hm : m i = 3) :
    IsUnit (phase s x m i) := by
  have hg := unit_gap h hu hi hm
  rw [gap,IsUnit.prod_iff] at hg
  rw [phase,weightProduct,IsUnit.prod_iff]
  exact fun j hj => (hg j hj).pow _

theorem Small.positive (hs : Small s m) (ht : (∑ i ∈ s, sign m i) = 0)
    (hi : 0 < s.card) : 0 < num s m 3 ∧ 1 < s.card := by
  rw [hs.sum] at ht
  have := counts hs.upper
  have := hs.double
  omega

theorem Small.size (hs : Small s m) (hi : 0 < num s m 3) :
    size s m + 2*num s m 0 = 2*(s.card-1)+num s m 1 := by
  have hx := sum_exponent hs.upper
  have := counts hs.upper
  have := hs.double
  unfold TwoFiftyFive.Triple.size
  omega

theorem phase_bound (h : Patch s x m u) (hs : Small s m)
    (hi : i ∈ s) (hm : m i = 3) (he : u = 7*v) :
    phase s x m i ∣ v^2 ∧ (num s m 1 = 2*num s m 0 → v^2 ∣ phase s x m i) := by
  induction s using Finset.strongInductionOn generalizing x u v with
  | _ s ih =>
    by_cases hu : u ∣ 7
    · have hn : (7:A) ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne h.ne)
      have hv := isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hn).mp
        (show 7*v ∣ 7*1 by rwa [mul_one,← he]))
      exact ⟨(unit_at h hu hi hm).dvd, fun _ => (hv.pow _).dvd⟩
    let z := red x i
    let t := fibre s (red x) z
    have ht : t ⊆ s := fibre_sub _ _ _
    have hs' := hs.sub ht
    have hi' : i ∈ t := mem_fibre.mpr ⟨hi,rfl⟩
    have hp := hs'.positive (balanced h hu hs (t := t) (z := z) rfl) (Finset.card_pos.mpr ⟨i,hi'⟩)
    obtain ⟨y,a,d,u',f,hd,p⟩ := h.down (t := t) (z := z) rfl hp.2
    obtain ⟨v',hv'⟩ := source p hp.1
    have h₇ : (7:A) ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne h.ne)
    have hv : v = d^(t.card-1)*v' := by
      apply mul_left_cancel₀ h₇
      rw [← he,hd,hv',mul_left_comm]
    have hh : t.card < s.card := h.spread.small z
    obtain ⟨hl,hr⟩ := ih t ⟨ht,fun e => hh.not_ge (Finset.card_le_card e)⟩ p hs' hi' hv'
    have hc := charge h ⟨v,he⟩ hs (t := t) (z := z) rfl
    have hk := f.factor (z := z) rfl hi' hm
    have := hs'.size hp.1
    rw [hv,mul_pow,← pow_mul]
    refine ⟨hk.dvd.trans (mul_dvd_mul (pow_dvd_pow _ (by omega)) hl),fun hj => ?_⟩
    have h₀ := num_sub m ht 0
    have hn : num t m 1 = 2*num t m 0 := by
      have := hs.light
      omega
    exact (mul_dvd_mul (pow_dvd_pow _ (by omega)) (hr hn)).trans hk.dvd'

end J2.Twenty345.Seven
