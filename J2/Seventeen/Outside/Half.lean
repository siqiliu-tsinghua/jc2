module

public import J2.Seventeen.Outside.Thirds
public import J2.Poles.SingleOrbit

/-! # The half-slope outside the paired orbit and the uniqueness of that orbit -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

variable [CharZero K] [IsAlgClosed K] {M : ℕ → ℕ → K} {w : K}
    (r : Frame P 1 2) (h : Column 21 4 P Q R H J)

include r h in
theorem Frame.half_kill (ho : (edge P 1 2).rootMultiplicity 0 < 42)
    (hn : ¬∃ w : K, w ≠ 0 ∧ (edge P 1 2).rootMultiplicity w = 18)
    (hv : Hit P G 1 2 1 z k) (hg : y K^2 ∣ G) : False := by
  obtain ⟨he,hs,_⟩ := r.hit hv
  have hw := hv.weight
  by_cases hz : z = 0
  · subst z
    have := r.mass ho
    rcases (show k = 18 ∨ k = 24 ∨ k = 30 by omega) with rfl|rfl|rfl
    · apply hv.exclude_equal (by decide) (by decide)
      obtain ⟨A,rfl⟩ := hg
      simp
    · have hc := r.cluster h (by decide) (by decide) he (by decide) (Or.inl rfl)
      exact hv.kill (by decide : 0 < 1) (by decide : 0 < 3) (by decide)
        hc.half₁ (zoom_y hg) (by decide)
    have hc := r.cluster h (by decide) (by decide) he (by decide) (Or.inl rfl)
    exact hv.kill (by decide : 0 < 1) (by decide : 0 < 3) (by decide)
      hc.half₂ (zoom_y hg) (by decide)
  have := r.orbit hz
  exact hn ⟨z,hz,by omega⟩

include r h in
theorem Frame.half_flat (m : Moments 21 4 P Q M) (ho : (edge P 1 2).rootMultiplicity 0 < 42)
    (hn : ¬∃ w : K, w ≠ 0 ∧ (edge P 1 2).rootMultiplicity w = 18) : Patterns P M := by
  apply flat r.level (by decide)
  · apply (m.sample 1 2 7 2).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    exact fun _ _ hv => r.half_kill h ho hn hv (dvd_refl _)
  · apply (m.sample 1 2 7 1).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 0) (by decide)
    intro z k hv
    have := hv.weight
    omega
  apply (m.sample 1 2 8 4).vanish h r.level (by decide) (by decide) (by decide)
    (by decide) (by decide) (t := 1) (by decide)
  exact fun _ _ hv => r.half_kill h ho hn hv (pow_dvd_pow _ (by decide))

omit [IsAlgClosed K] in
include r h in
theorem Frame.half_orbit (hw : w ≠ 0) (hw' : (edge P 1 2).rootMultiplicity w = 18)
    (he : (edge P 1 2).rootMultiplicity z = k) (hk : 9 ≤ k) :
    z^2 = w^2 ∧ k = 18 := by
  have ht : Top (dir 2 1) P 42 := top_of_mem r.level h.vertex (by simp [wt_idx])
  obtain ⟨T,hT⟩ := face_orbits (by decide : 0 < 2) ht
  change Orbits (edge P 1 2) T 2 ((edge P 1 2).rootMultiplicity 0) at hT
  have hz : z ≠ 0 := by
    intro e
    have := r.orbit hw
    subst z
    omega
  rw [hT.order hz] at he
  rw [hT.order hw] at hw'
  have hx : z^2 = w^2 := by
    by_contra hn
    have := Cover.two_orders hT.ne hn
    have hh := hT.total
    rw [r.degree] at hh
    omega
  exact ⟨hx,by rw [← he,hx,hw']⟩

end J2.Seventeen
