module

public import J2.Twenty345.Seven.Cluster

/-! # A strict valuation bound on the cluster carrying the excess of seven -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

theorem strict (h : Patch s x m u) (hs : Small s m) (hu : ¬u ∣ 7) (he : u = 7*v)
    (ht : t = fibre s (red x) z) (hc : num t m 1+7 = 2*num t m 0)
    (hi : i ∈ t) (hm : m i = 3) :
    ¬ v^2 ∣ phase s x m i := by
  have hs' := hs.sub (ht.symm ▸ fibre_sub _ _ _ : t ⊆ s)
  have hp := hs'.positive (balanced h hu hs ht) (Finset.card_pos.mpr ⟨i,hi⟩)
  obtain ⟨y,a,d,u',f,hd,p⟩ := h.down ht hp.2
  obtain ⟨v',hv'⟩ := source p hp.1
  have h₇ : (7:A) ≠ 0 := left_ne_zero_of_mul (he.symm.trans_ne h.ne)
  have hv : v = d^(t.card-1)*v' := by
    apply mul_left_cancel₀ h₇
    rw [← he,hd,hv',mul_left_comm]
  have hh := (phase_bound p hs' hi hm hv').1
  intro he'
  have hk := (he'.trans (f.factor ht hi hm).dvd).trans (mul_dvd_mul_left _ hh)
  rw [hv,mul_pow,← pow_mul,mul_dvd_mul_iff_right
      (pow_ne_zero _ (right_ne_zero_of_mul (hv'.symm.trans_ne p.ne))),pow_dvd_pow_iff f.ne
      (by rw [← residue_ne_zero_iff_isUnit,f.small];simp)] at hk
  have := hs'.size hp.1
  omega

end J2.Twenty345.Seven
