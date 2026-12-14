module

public import J2.Seventeen.Outside.Thirds
public import J2.Poles.SingleOrbit

/-! # The half-slope outside the paired orbit and the uniqueness of that orbit -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable [CharZero K] [IsAlgClosed K] {M : ℕ → ℕ → K} {w : K}
    (hm : m = 21 ∨ m = 24) (r : Frame m P 1 2) (h : Column m 4 P Q R H J)

include hm r h in
theorem Frame.half_kill (ho : (edge m P 1 2).rootMultiplicity 0 < (2*m))
    (hn : ¬∃ w : K, w ≠ 0 ∧ (edge m P 1 2).rootMultiplicity w = 2*m-24)
    (hv : Hit m P G 1 2 1 z k) (hg : y K^2 ∣ G) : False := by
  obtain ⟨he,hs,_⟩ := r.hit hv
  have hw := hv.weight
  by_cases hz : z = 0
  · subst z
    have := r.mass ho
    have hc := r.cluster h (by omega) (by decide) he (by omega) (Or.inl rfl)
    have hp := hc.safe (d := 3) (by decide) (by omega) (by
      rcases hm with rfl|rfl
      · rcases (show k = 18 ∨ k = 24 ∨ k = 30 by omega) with rfl|rfl|rfl <;> decide +kernel
      rcases (show k = 24 ∨ k = 30 ∨ k = 36 by omega) with rfl|rfl|rfl <;> decide +kernel)
    exact hv.kill (by decide : 0 < 1) (by decide : 0 < 3) (by omega)
      (by simpa using hp) (zoom_y hg) (by omega)
  have := r.orbit hz
  exact hn ⟨z,hz,by omega⟩

include hm r h in
theorem Frame.half_flat (t : Moments m 4 P Q M) (ho : (edge m P 1 2).rootMultiplicity 0 < (2*m))
    (hn : ¬∃ w : K, w ≠ 0 ∧ (edge m P 1 2).rootMultiplicity w = 2*m-24) : FlatValues M := by
  refine ⟨?_,?_,?_⟩
  · apply (t.sample 1 2 7 2).vanish h r.level (by decide) (by omega) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    exact fun _ _ hv => r.half_kill hm h ho hn hv (dvd_refl _)
  · apply (t.sample 1 2 7 1).vanish h r.level (by decide) (by omega) (by decide)
      (by decide) (by decide) (t := 0) (by decide)
    intro z k hv
    have := hv.weight
    omega
  apply (t.sample 1 2 8 4).vanish h r.level (by decide) (by omega) (by decide)
    (by decide) (by decide) (t := 1) (by decide)
  exact fun _ _ hv => r.half_kill hm h ho hn hv (pow_dvd_pow _ (by decide))

omit [IsAlgClosed K] in
include hm r h in
theorem Frame.half_orbit (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-24)
    (he : (edge m P 1 2).rootMultiplicity z = k) (hk : m-12 ≤ k) :
    z^2 = w^2 ∧ k = 2*m-24 := by
  have ht : Top (dir 2 1) P (↑(2*m:ℕ)*↑(1:ℕ)) := top_of_mem r.level h.vertex (by simp [wt_idx])
  obtain ⟨T,hT⟩ := face_orbits (by decide : 0 < 2) ht
  change Orbits (edge m P 1 2) T 2 ((edge m P 1 2).rootMultiplicity 0) at hT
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
