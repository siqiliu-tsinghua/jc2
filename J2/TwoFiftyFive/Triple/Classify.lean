module

public import J2.TwoFiftyFive.Triple.P2030
public import J2.TwoFiftyFive.Triple.P2111
public import J2.TwoFiftyFive.Triple.P3002
public import J2.TwoFiftyFive.Triple.P3002Linear
public import J2.TwoFiftyFive.Triple.P3051
public import J2.TwoFiftyFive.Triple.P3120
public import J2.TwoFiftyFive.Triple.P3132
public import J2.TwoFiftyFive.Triple.P3201
public import J2.TwoFiftyFive.Triple.P3213
public import J2.TwoFiftyFive.Triple.P4011
public import J2.TwoFiftyFive.Triple.P4011Linear
public import J2.TwoFiftyFive.Triple.P4023
public import J2.TwoFiftyFive.Triple.P4023Linear
public import J2.TwoFiftyFive.Triple.P4104
public import J2.TwoFiftyFive.Triple.P4104Linear

/-! # The only possible positive fibre in characteristic eleven -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial ClockReduction

variable {ι F : Type*} [Field F] [CharP F 11]
    {t : Finset ι} {m : ι → ℕ} {x : ι → F} {a b c u : F}

theorem Problem.exceptional (h : Problem t x m a b c u) :
    Shape t m 4 1 0 4 ∧ b = 0 := by
  rcases h.cases with hs|hs|hs|hs|⟨hb,hs|hs|hs|hs|hs|hs|hs⟩ <;>
    obtain ⟨q,r,w,p,hp,hv⟩ := h.system hs (by decide)
      (by rw [Ne,CharP.cast_eq_zero_iff F 11]; decide)
  · cases p
    · exact (P3002.impossible hv).elim
    exact (P3002Linear.impossible hv).elim
  · cases p
    · exact (P4011.impossible hv).elim
    exact (P4011Linear.impossible hv).elim
  · cases p
    · exact ⟨hs,hp.mp rfl⟩
    exact (P4104Linear.impossible hv).elim
  · cases p
    · exact (P4023.impossible hv).elim
    exact (P4023Linear.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P2030.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P2111.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P3120.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P3201.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P3051.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P3132.impossible hv).elim
  · rw [hp.mpr hb] at hv
    exact (P3213.impossible hv).elim

theorem Problem.centered (h : Problem t x m a b c u) (hc : (part t x m 3).coeff 3 = 0) :
    let f := part t x m
    b = 0 ∧ (f 3).coeff 2 = 0 ∧ (f 3).coeff 1 = 0 ∧ (f 2).coeff 0 = 0 ∧
      bracket (f 3) (f 2) (f 1) (f 0) = C u := by
  obtain ⟨hs,hb⟩ := h.exceptional
  have ht := hs.triples
  have hn : 0 < num t m 3 := by omega
  have hp : 0 < t.card := hn.trans_le (Finset.card_le_card (fibre_sub ..))
  let f := part t x m
  have hw : bracket (f 3) (f 2) (f 1) (f 0) = C u := by
    rw [← (factored x hs.upper).2]
    exact h.signed.numerator_eq h.distinct hp
  obtain ⟨r,w,p,hp,hw',he⟩ := h.monic_line hn hs.upper
  rw [hp.mpr hb] at he
  have hv : System 4 1 0 4 false (f 3) (f 2) (f 1) (f 0) r u w :=
    ⟨part_monic ..,part_monic ..,part_monic ..,part_monic ..,
      (part_degree ..).trans ht,(part_degree ..).trans hs.doubles,
      (part_degree ..).trans hs.singles,(part_degree ..).trans hs.extra,hc,h.source,hw',hw,he⟩
  obtain ⟨ht₂,ht₁,hd⟩ := P4104.constraints hv
  exact ⟨hb,ht₂,ht₁,hd,hw⟩

end J2.TwoFiftyFive.Triple
