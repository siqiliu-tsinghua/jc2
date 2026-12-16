module

public import J2.TwentyThree.Small
public import J2.Poles.SingleOrbit

/-! # The constrained pair of opposite roots on the half-slope -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Poles Residue
open Seventeen (edge primitive_gaps reduce_level outside Sample Moments)

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable [CharZero K] [IsAlgClosed K] {M : ℕ → ℕ → K} {w : K}
    (hm : m = 28 ∨ m = 32) (r : Frame m P 1 2) (h : Column m 4 P Q R H J)

include hm r h in
theorem Frame.half_root (t : Moments m 4 P Q M) (ho : (edge m P 1 2).rootMultiplicity 0 < 2*m) :
    ∃ z : K, z ≠ 0 ∧ (edge m P 1 2).rootMultiplicity z = 2*m-32 := by
  obtain ⟨z,k,hv⟩ := h.pole (t.sample 1 2 9 2) r.level (by decide) (by omega)
    (by decide) (by decide) (by decide) (h.profile t).second
  obtain ⟨he,hs,_⟩ := r.hit hv
  have hw := hv.weight
  by_cases hz : z = 0
  · subst z
    have := r.mass ho
    have hc := r.cluster h (by omega) (by decide) he (by omega) (Or.inl rfl)
    have hp := hc.safe (d := 3) (by decide) (by omega) (by
      rcases hm with rfl|rfl
      · rcases (show k = 24 ∨ k = 32 ∨ k = 40 by omega) with rfl|rfl|rfl <;> decide +kernel
      rcases (show k = 32 ∨ k = 40 ∨ k = 48 by omega) with rfl|rfl|rfl <;> decide +kernel)
    exact (hv.kill (by decide : 0 < 1) (by decide : 0 < 3) (by omega)
      (by simpa using hp) (Seventeen.zoom_y (dvd_refl (y K^2))) (by omega)).elim
  have := r.orbit hz
  exact ⟨z,hz,by omega⟩

omit [IsAlgClosed K] in
include hm r h in
theorem Frame.half_orbit (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-32)
    (he : (edge m P 1 2).rootMultiplicity z = k) (hk : m-16 ≤ k) :
    z^2 = w^2 ∧ k = 2*m-32 := by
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


variable (t : Moments m 4 P Q M)
include hm r h t

theorem Frame.pair_first (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-32) :
    M 9 2 = w^2*M 8 0 := by
  have g := (t.sample 1 2 9 2).sub (t.sample 1 2 8 0) (by decide) rfl (w^2)
  apply sub_eq_zero.mp
  apply h.vanish g r.level (by decide) (by omega) (by decide) (by decide)
    (by decide) (t := 1) (by decide)
  intro z k hv
  have hh := hv.weight
  obtain ⟨he,rfl⟩ := r.half_orbit hm h hw hw' (r.hit hv).1 (by omega)
  apply hv.exclude_equal (by omega) (by omega)
  simp [he]

theorem Frame.pair_second (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-32)
    (hz : M 8 1 = 0) : M 10 5 = 2*w^2*M 9 3 := by
  have g₁ := (t.sample 1 2 10 5).sub (t.sample 1 2 9 3) (by decide) rfl (w^2)
  have g₂ := (t.sample 1 2 9 3).sub (t.sample 1 2 8 1) (by decide) rfl (w^2)
  have g := g₁.sub g₂ (by decide) rfl (w^2)
  rw [hz,show y K^5-MvPolynomial.C (w^2)*y K^3-
    MvPolynomial.C (w^2)*(y K^3-MvPolynomial.C (w^2)*y K^1) =
      y K*(y K^2-MvPolynomial.C (w^2))^2 by ring] at g
  have hs : M 10 5-w^2*M 9 3-w^2*(M 9 3-w^2*0) = 0 := by
    apply h.vanish g r.level (by decide) (by omega) (by decide) (by decide)
      (by decide) (t := 2) (by decide)
    intro z k hv
    have hh := hv.weight
    obtain ⟨he,rfl⟩ := r.half_orbit hm h hw hw' (r.hit hv).1 (by omega)
    have hc := r.cluster h (by omega) (by decide) (r.hit hv).1 hv.pos (Or.inr rfl)
    have hd := zoom_factor (G := y K^2-MvPolynomial.C (w^2)) (z := z) (by simp [he])
    have hp := hc.safe (d := 1) (by decide) (by omega)
      (by rcases hm with rfl|rfl <;> decide +kernel)
    apply hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by omega)
      (by simpa using hp) (r := 2) _ (by omega)
    rw [map_mul,map_mul,map_pow,map_pow]
    apply dvd_mul_of_dvd_right
    simpa using pow_dvd_pow_of_dvd hd 2
  linear_combination hs

theorem Frame.half (ho : (edge m P 1 2).rootMultiplicity 0 < 2*m) : False := by
  obtain ⟨w,hw,he⟩ := r.half_root hm h t ho
  have p := h.profile t
  exact p.paired _ (pow_ne_zero 2 hw) (r.pair_first hm h t hw he)
    (r.pair_second hm h t hw he p.gap)

end J2.TwentyThree
