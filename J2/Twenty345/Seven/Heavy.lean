module

public import J2.Twenty345.Seven.Range

/-! # Exactly one residue class carries the excess of seven -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Seven
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 7]

theorem heavy (h : Patch s x m u) (hs : Shape s m 5 0 5 6) :
    ∃ z ∈ s.image (red x), num (fibre s (red x) z) m 1+7 = 2*num (fibre s (red x) z) m 0 ∧
      ∀ w, w ≠ z → num (fibre s (red x) w) m 1 = 2*num (fibre s (red x) w) m 0 := by
  have hp : 0 < num s m 3 := by rw [hs.triples];decide
  have hc (z) := charge h (source h hp) (small hs) (z := z) rfl
  have he : ∃ z ∈ s.image (red x), num (fibre s (red x) z) m 1+7 =
      2*num (fibre s (red x) z) m 0 := by
    by_contra! hn
    have hh : num s m 1 = 2*num s m 0 := by
      rw [← num_sum s m (red x) 1,← num_sum s m (red x) 0,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z hz => (hc z).resolve_right (hn z hz))
    rw [hs.singles,hs.extra] at hh
    contradiction
  obtain ⟨z,hz,he⟩ := he
  refine ⟨z,hz,he,fun w hw => ?_⟩
  have ht : fibre s (red x) w ⊆ s \ fibre s (red x) z := by
    intro i hi
    obtain ⟨hi,hw'⟩ := mem_fibre.mp hi
    exact Finset.mem_sdiff.mpr ⟨hi,fun hh => hw (hw'.symm.trans (mem_fibre.mp hh).2)⟩
  have hh := num_sub m ht 0
  have hx := num_sdiff m (fibre_sub s (red x) z) 0
  rw [hs.extra] at hx
  specialize hc w
  omega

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
