module

public import J2.Seventeen.Outside.Half

/-! # The two moment differences for a pair of ninefold or twelvefold roots -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

variable [CharZero K] [IsAlgClosed K] {M : ℕ → ℕ → K} {w : K}
    (hm : m = 21 ∨ m = 24) (r : Frame m P 1 2) (h : Column m 4 P Q R H J) (t : Moments m 4 P Q M)
include hm r h t

theorem Frame.pair_first (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-24) :
    M 7 2 = w^2*M 6 0 := by
  have g := (t.sample 1 2 7 2).sub (t.sample 1 2 6 0) (by decide) rfl (w^2)
  apply sub_eq_zero.mp
  apply g.vanish h r.level (by decide) (by omega) (by decide) (by decide)
    (by decide) (t := 1) (by decide)
  intro z k hv
  have hh := hv.weight
  obtain ⟨he,rfl⟩ := r.half_orbit hm h hw hw' (r.hit hv).1 (by omega)
  apply hv.exclude_equal (by omega) (by omega)
  simp [he]

theorem Frame.pair_second (hw : w ≠ 0) (hw' : (edge m P 1 2).rootMultiplicity w = 2*m-24)
    (hz : M 6 1 = 0) : M 8 5 = 2*w^2*M 7 3 := by
  have g₁ := (t.sample 1 2 8 5).sub (t.sample 1 2 7 3) (by decide) rfl (w^2)
  have g₂ := (t.sample 1 2 7 3).sub (t.sample 1 2 6 1) (by decide) rfl (w^2)
  have g := g₁.sub g₂ (by decide) rfl (w^2)
  rw [hz,show y K^5-MvPolynomial.C (w^2)*y K^3-
    MvPolynomial.C (w^2)*(y K^3-MvPolynomial.C (w^2)*y K^1) =
      y K*(y K^2-MvPolynomial.C (w^2))^2 by ring] at g
  have hs : M 8 5-w^2*M 7 3-w^2*(M 7 3-w^2*0) = 0 := by
    apply g.vanish h r.level (by decide) (by omega) (by decide) (by decide)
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

theorem Frame.half (ho : (edge m P 1 2).rootMultiplicity 0 < (2*m))
    (hz : M 6 1 = 0) : PairOrFlat M := by
  by_cases hn : ∃ w : K, w ≠ 0 ∧ (edge m P 1 2).rootMultiplicity w = 2*m-24
  · obtain ⟨w,hw,hw'⟩ := hn
    exact .inl ⟨w^2,pow_ne_zero 2 hw,r.pair_first hm h t hw hw',r.pair_second hm h t hw hw' hz⟩
  exact .inr (r.half_flat hm h t ho hn)

end J2.Seventeen
