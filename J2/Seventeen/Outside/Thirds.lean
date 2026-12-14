module

public import J2.Seventeen.Outside.Small
public import J2.Seventeen.Outside.Depths

/-! # The two-thirds face forced by the nonzero sixth moment -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R G : Plane K} {H : K[X]} {J z : K}
    {m a b i j k γ : ℕ} {w : Weight}

theorem zoom_y {u v : ℕ} (hg : y K^j ∣ G) :
    x K^(u*j) ∣ zoom u v (center 0 G) := by
  have h₁ : center (0:K) (y K) = y K := by simp [center]
  have h₂ : zoom u v (y K) = x K^u*y K := subst_y _ _
  have hd := map_dvd (zoom u v) (map_dvd (center 0) hg)
  rw [map_pow,h₁,map_pow,h₂,mul_pow,← pow_mul] at hd
  exact (dvd_mul_right _ _).trans hd

variable [CharZero K] [IsAlgClosed K] (hm : m = 21 ∨ m = 24)
include hm

theorem Frame.thirds_order (r : Frame m P 2 3)
    (ho : (edge m P 2 3).rootMultiplicity 0 < (2*m))
    (h : Column m 4 P Q R H J) {M : ℕ → ℕ → K}
    (w : Moments m 4 P Q M) (hn : M 6 0 ≠ 0) :
    (edge m P 2 3).rootMultiplicity 0 = 2*m-18 := by
  obtain ⟨z,k,hz⟩ := (w.sample 2 3 6 0).pole h r.level (by decide) (by omega)
    (by decide) (by decide) (by decide) hn
  obtain ⟨hk,_,_⟩ := r.hit hz
  have hw := hz.weight
  have := r.mass ho
  by_cases he : z = 0
  · subst z; omega
  have := r.orbit he
  omega

theorem Frame.thirds_kill {t : ℤ} (r : Frame m P 2 3)
    (ho : (edge m P 2 3).rootMultiplicity 0 = 2*m-18)
    (h : Column m 4 P Q R H J) (hv : Hit m P G 2 3 t z k)
    (ht : t ≤ 4) (hg : y K^j ∣ G) (hj : t ≤ 1+j) : False := by
  obtain ⟨he,_,_⟩ := r.hit hv
  have hw := hv.weight.trans (mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg k))
  by_cases hz : z = 0
  · subst z
    rw [ho] at he
    subst k
    have hc := r.cluster h (by omega) (by decide) ho (by omega) (Or.inl rfl)
    have hs : Bound (inward 1 1) (center 0 (outside m P 2 3)) (-↑(2*m-18:ℕ)) := by
      rcases hm with rfl|rfl
      · exact hc.large
      exact hc.safe (d := 1) (by decide) (by decide) (by decide +kernel)
    rcases hm with rfl|rfl <;>
      exact hv.kill (by decide : 0 < 1) (by decide : 0 < 1) (by decide)
        hs (zoom_y hg) (by omega)
  have := r.orbit hz
  omega

theorem Column.thirds {M : ℕ → ℕ → K} (h : Column m 4 P Q R H J)
    (w : Moments m 4 P Q M) (hn : M 6 0 ≠ 0)
    (r : Frame m P 2 3) (ho : (Seventeen.edge m P 2 3).rootMultiplicity 0 < (2*m)) :
    FlatValues M := by
  have hx := r.thirds_order hm ho h w hn
  refine ⟨?_,?_,?_⟩
  · apply (w.sample 2 3 7 2).vanish h r.level (by decide) (by omega) (by decide)
      (by decide) (by decide) (t := 3) (by decide)
    exact fun _ _ hv => r.thirds_kill hm hx h hv (by decide) (j := 2) (dvd_refl _) (by decide)
  · apply (w.sample 2 3 7 1).vanish h r.level (by decide) (by omega) (by decide)
      (by decide) (by decide) (t := 1) (by decide)
    exact fun _ _ hv => r.thirds_kill hm hx h hv (by decide) (j := 1) (dvd_refl _) (by decide)
  · apply (w.sample 2 3 8 4).vanish h r.level (by decide) (by omega) (by decide)
      (by decide) (by decide) (t := 4) (by decide)
    exact fun _ _ hv => r.thirds_kill hm hx h hv (by decide) (j := 4) (dvd_refl _) (by decide)

end J2.Seventeen
