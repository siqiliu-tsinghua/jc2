module

public import J2.Triple364Axis.Input

/-! # Local vanishing up to the first triple or quadruple moment -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open MomentOrder RatioMoment

variable [IsAlgClosed K]

namespace Setup
variable (h : Setup P Q f L J)
include h

omit [CharZero K] in
theorem past (prev : ∀ j < i, Quiet P Q 128 j) (hz : f.rootMultiplicity z = k) (hk : 0 < k) :
    Before (center z P^1) (center z Q) (3*k) 128 i := by
  rw [pow_one]
  exact before prev h.tests.pos h.tests.monic h.tests.degree (by decide)
    (Nat.mul_pos (by decide) hk) (h.ord hz)

theorem local_vanish (prev : ∀ j < i, Quiet P Q 128 j) (hz : 0 < f.rootMultiplicity z)
    (hj : i ≤ 8 ∨ i = 9 ∧ (1 < f.rootMultiplicity z → 1 ≤ j))
    (hv : Value (center z P) (y K^j*center z Q) (3*f.rootMultiplicity z) 128 i v) :
    v = 0 := by
  rcases h.mass hz with ht|ht|ht
  · rw [ht] at hv
    exact h.light (by omega) hv
  · obtain ⟨U,V,p,_,d⟩ := (h.chart ht (by decide)).forced
      (by decide +kernel) (by decide : Nat.Coprime 9 4) rfl
    rw [ht] at hv
    have hh := (h.past prev ht (by decide)).move (G := y K^j) (by decide) p
      (v := v) (by rwa [pow_one])
    rw [← pow_one V] at hh
    rcases hj with hi|⟨hi,hj⟩
    · exact delayed d (p := 1) (by decide) (Nat.zero_le _) (by omega) (by decide) hh
    exact delayed d (p := 1) (by decide) (hj (by omega)) (by omega) (by decide) hh
  obtain ⟨U,V,p,_,d⟩ := (h.chart ht (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 3) rfl
  rw [ht] at hv
  have hh := (h.past prev ht (by decide)).move (G := y K^j) (by decide) p
    (v := v) (by rwa [pow_one])
  rw [← pow_one V] at hh
  rcases hj with hi|⟨hi,hj⟩
  · exact delayed d (p := 1) (by decide) (Nat.zero_le _) (by omega) (by decide) hh
  exact delayed d (p := 1) (by decide) (hj (by omega)) (by omega) (by decide) hh

theorem prior (i : ℕ) (hi : i < 9) : Quiet P Q 128 i := by
  refine h.tests.quiet (by omega) ?_
  intro j hj prev
  refine sparse_group h.first h.monic.ne_zero (k := 3) le_rfl (Or.inl rfl) ?_
  intro z hz d v _ hv
  exact h.local_vanish prev hz (.inl (by omega)) hv

theorem ninth (hl : Opposite.masses L ≠ [3,3,3]) : Quiet P Q 128 9 := by
  let φ : ℕ → ℕ := fun n => if 1 < n then 1 else 0
  have hd : ∑ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) ≤ 6 := by
    rw [h.orbit.sum φ (by decide +kernel),h.orbit.order_zero,← Opposite.masses_sum L]
    rcases h.orders with hr|hr|hr|hr
    · rw [hr]; decide +kernel
    · contradiction
    · rw [hr]; decide +kernel
    · rw [hr]; decide +kernel
  refine h.tests.quiet (by decide) ?_
  intro j hj prev
  by_cases hi : j < 9
  · refine sparse_group h.first h.monic.ne_zero (k := 3) le_rfl (Or.inl rfl) ?_
    intro z hz d v _ hv
    exact h.local_vanish prev hz (.inl (by omega)) hv
  obtain rfl : j = 9 := by omega
  have hs (z : K) (hz : z ∈ (border P).roots.toFinset) : 0 < f.rootMultiplicity z := by
    rw [h.first,GD.root_mem (pow_ne_zero _ h.monic.ne_zero),order_pow h.monic.ne_zero] at hz
    omega
  refine ⟨fun z => φ (f.rootMultiplicity z),6,?_,Or.inr (by decide),?_⟩
  · exact (Finset.sum_le_sum_of_subset (fun z hz => (GD.root_mem h.monic.ne_zero).mpr
      (hs z hz))).trans hd
  intro z hz d v hw hv
  rw [h.ord rfl] at hv
  exact h.local_vanish prev (hs z hz) (.inr ⟨rfl,fun hm => by simpa [φ,hm] using hw⟩) hv

theorem no_triple (hl : Opposite.masses L ≠ [3,3,3]) (hz : f.rootMultiplicity z = 3) :
    False := by
  have hv := (h.ninth hl).at_order h.tests.monic (h.ord hz) (by decide) 0
  rw [pow_zero,one_mul] at hv
  exact (h.law hz hv).ne h.jn rfl

end Setup

end J2.Triple364Axis
