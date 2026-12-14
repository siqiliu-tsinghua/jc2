module

public import J2.Seventeen.Outside.Small
public import J2.Seventeen.Outside.Depths

/-! # The two-thirds face forced by the nonzero sixth moment -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {a b i j k γ : ℕ} {w : Weight}

theorem zoom_y {u v : ℕ} (hg : y K^j ∣ G) :
    x K^(u*j) ∣ zoom u v (center 0 G) := by
  have h₁ : center (0:K) (y K) = y K := by simp [center]
  have h₂ : zoom u v (y K) = x K^u*y K := subst_y _ _
  have hd := map_dvd (zoom u v) (map_dvd (center 0) hg)
  rw [map_pow,h₁,map_pow,h₂,mul_pow,← pow_mul] at hd
  exact (dvd_mul_right _ _).trans hd

variable [CharZero K] [IsAlgClosed K]

theorem Frame.thirds_order (r : Frame P 2 3)
    (ho : (edge P 2 3).rootMultiplicity 0 < 42)
    (h : Column 21 4 P Q R H J) {M : ℕ → ℕ → K}
    (m : Moments 21 4 P Q M) (hn : M 6 0 ≠ 0) :
    (edge P 2 3).rootMultiplicity 0 = 24 := by
  obtain ⟨z,k,hz⟩ := (m.sample 2 3 6 0).pole h r.level (by decide) (by decide)
    (by decide) (by decide) (by decide) hn
  obtain ⟨hk,_,_⟩ := r.hit hz
  have hw := hz.weight
  have := r.mass ho
  by_cases he : z = 0
  · subst z; omega
  have := r.orbit he
  omega

theorem Frame.thirds_kill {t : ℤ} (r : Frame P 2 3)
    (ho : (edge P 2 3).rootMultiplicity 0 = 24)
    (h : Column 21 4 P Q R H J) (hv : Hit P G 2 3 t z k)
    (ht : t ≤ 4) (hg : y K^j ∣ G) (hj : t ≤ 1+j) : False := by
  obtain ⟨he,_,_⟩ := r.hit hv
  have hw := hv.weight.trans (mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg k))
  by_cases hz : z = 0
  · subst z
    rw [ho] at he
    subst k
    have hc := r.cluster h (by decide) (by decide) ho (by decide) (Or.inl rfl)
    exact hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
      hc.large (zoom_y hg) (by omega)
  have := r.orbit hz
  omega

theorem Column.thirds {M : ℕ → ℕ → K} (h : Column 21 4 P Q R H J)
    (m : Moments 21 4 P Q M) (hn : M 6 0 ≠ 0)
    (r : Frame P 2 3) (ho : (Seventeen.edge P 2 3).rootMultiplicity 0 < 42) :
    Patterns P M := by
  have hx := r.thirds_order ho h m hn
  apply flat r.level (by decide)
  · apply (m.sample 2 3 7 2).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 3) (by decide)
    exact fun _ _ hv => r.thirds_kill hx h hv (by decide) (j := 2) (dvd_refl _) (by decide)
  · apply (m.sample 2 3 7 1).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    exact fun _ _ hv => r.thirds_kill hx h hv (by decide) (j := 1) (dvd_refl _) (by decide)
  · apply (m.sample 2 3 8 4).vanish h r.level (by decide) (by decide) (by decide)
      (by decide) (by decide) (t := 4) (by decide)
    exact fun _ _ hv => r.thirds_kill hx h hv (by decide) (j := 4) (dvd_refl _) (by decide)

end J2.Seventeen
