module

public import J2.Eight351.Counts

/-! # The counts and scale equation in two different residue classes -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Reduction
open ClockReduction IsLocalRing
open TwoFiftyFive.Triple (num num_sub num_sdiff)
variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}

theorem positive_counts {h l e : ℕ} (hh : h ≤ 3) (hl : l ≤ 6) (he : e ≤ 11)
    (hd : 19 ∣ 13*(h:ℤ)-l-3*e) (hp : 0 < 13*(h:ℤ)-l-3*e) :
    (h = 2 ∧ ((l = 1 ∧ e = 2) ∨ (l = 4 ∧ e = 1))) ∨
    (h = 3 ∧ ((l < 3 ∧ e < 7) ∨ (l < 6 ∧ e < 6))) := by
  obtain ⟨n,hn⟩ := hd
  have h₂ : h = 2 ∨ h = 3 := by omega
  have h₃ : n = 1 ∨ n = 2 := by omega
  rcases h₂ with rfl|rfl <;> rcases h₃ with rfl|rfl <;> omega

theorem incompatible {l e h' l' e' : ℕ} (h : (l = 1 ∧ e = 2) ∨ (l = 4 ∧ e = 1))
    (hh : h' + 2 ≤ 3) (hl : l' ≤ 6) (hp : 0 < h')
    (hd : 19 ∣ 13*(h':ℤ)-l'-3*e')
    (he : (2*l+3*2-3)*(e'+l'+h'-1) = (2*l'+3*h'-3)*(e+l+2-1)) : False := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Rows.classify (h : Rows s m) (ht : t ⊆ s)
    (hd : 19 ∣ ∑ i ∈ t, sign m i) (hp : 0 < ∑ i ∈ t, sign m i)
    (hc : num t m 8 = 2 → ∃ r ⊆ s \ t, 0 < num r m 8 ∧ (19 ∣ ∑ i ∈ r, sign m i) ∧
      size t m*(r.card-1) = size r m*(t.card-1))
    : num t m 8 = 3 ∧ ((num t m 1 < 3 ∧ num t m 0 < 7) ∨
      (num t m 1 < 6 ∧ num t m 0 < 6)) := by
  have het := h.each.mono ht
  rw [het.weight] at hd hp
  rcases positive_counts ((num_sub m ht 8).trans_eq h.heavy) ((num_sub m ht 1).trans_eq h.light)
    ((num_sub m ht 0).trans_eq h.extra) hd hp with ⟨hh,hl⟩ | ok
  · obtain ⟨r,hr,hrp,hrd,he⟩ := hc hh
    have hs : r ⊆ s := hr.trans Finset.sdiff_subset
    have her := h.each.mono hs
    rw [her.weight] at hrd
    rw [her.size,het.size,her.count,het.count,hh] at he
    have h₀ := num_sub m hr 8
    have h₁ := num_sdiff m ht 8
    have h₂ := h.heavy
    exact (incompatible hl (by omega) ((num_sub m hs 1).trans_eq h.light) hrp hrd he).elim
  exact ok

end Reduction

end J2.Eight351
