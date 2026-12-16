module

public import J2.TwentyThree.Profile
public import J2.TwentyThree.Lower
public import J2.TwentyThree.Sample
public import J2.TwentyThree.Local
public import J2.Seventeen.Outside.Thirds

/-! # Excluding all small slopes and the two-thirds split -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial Poles Residue
open Seventeen (edge primitive_gaps reduce_level outside Sample Moments)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {H : K[X]} {J : K} {m a b : ℕ}
    {M : ℕ → ℕ → K} (h : Column m 4 P Q R H J) (t : Moments m 4 P Q M)
include h t

theorem Column.small (hp : Level (dir b a) P (2*m)) (hb : 0 < b)
    (hl : 16*b ≤ 2*m*a) (hu : a ≤ 2*b)
    (he : ∀ z : K, (3*(a:ℤ)-b)*(edge m P a b).rootMultiplicity z <
      (↑(2*m*a-16*b:ℕ):ℤ)) : False := by
  obtain ⟨z,k,r⟩ := h.pole (t.sample a b 9 2) hp hb hl hu (by decide) (by decide)
    (h.profile t).second
  have hs : (edge m P a b).rootMultiplicity z = k := by
    have eq : border (outside m P a b) = edge m P a b := hp.border_reindex _
    rw [← eq,r.order]
  have hv := he z
  rw [hs] at hv
  exact hv.not_ge (by simpa using r.weight)

variable (hm : m = 28 ∨ m = 32)
include hm

theorem Column.boundary (hp : Level (dir (cutoff m) 3) P (2*m)) : False := by
  rcases hm with rfl|rfl
  · apply h.small t (a := 3) (b := 10) hp (by decide) (by decide) (by decide)
    intro z
    omega
  apply h.small t (a := 3) (b := 11) hp (by decide) (by decide) (by decide)
  intro z
  omega

theorem Frame.thin (r : Frame m P a b) (ho : (edge m P a b).rootMultiplicity 0 < 2*m)
    (ha : (a = 2 ∧ b = 5) ∨ (m = 32 ∧ a = 3 ∧ b = 5) ∨ (m = 32 ∧ a = 2 ∧ b = 7)) :
    False := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    apply h.small t r.level (by decide) (by omega) (by decide) <;>
    intro z <;> by_cases hz : z = 0
  all_goals
    first
    | subst z; have := r.mass ho; omega
    | have := r.orbit hz; omega

/-- At slopes one and two thirds, the zeroth moment reaches the equality
case of the pole bound. Hence the central group stays intact to depth one. -/
theorem Frame.sharp_center (r : Frame m P a b)
    (o : (a = 1 ∧ b = 1 ∧ (edge m P a b).rootMultiplicity 0 = 2*m-16) ∨
      (a = 2 ∧ b = 3 ∧ (edge m P a b).rootMultiplicity 0 < 2*m)) : False := by
  have he : 16*b < 2*m*a := by rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega
  have hu : a ≤ 2*b := by rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> decide
  obtain ⟨z,k,hz⟩ := h.pole (t.sample a b 8 0) r.level r.bp he.le hu
    (by decide) (by decide) (h.profile t).first
  obtain ⟨hk,_,_⟩ := r.hit hz
  have hw := hz.weight
  have ho : (edge m P a b).rootMultiplicity 0 < 2*m := by
    rcases o with ⟨rfl,rfl,h₀⟩|⟨rfl,rfl,h₀⟩ <;> omega
  have hh := r.mass ho
  have h₀ : z = 0 := by
    by_contra hn
    have := r.orbit hn
    rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega
  subst z
  have hs := hz.sharp (by omega) (by rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega)
  obtain ⟨w,l,hv⟩ := h.pole (t.sample a b 9 2) r.level r.bp he.le hu
    (by decide) (by decide) (h.profile t).second
  obtain ⟨hl,_,_⟩ := r.hit hv
  have hw' := hv.weight
  have h₁ : w = 0 := by
    by_contra hn
    have := r.orbit hn
    rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega
  subst w
  rw [hk] at hl
  subst l
  apply hv.kill (by decide : 0 < 1) (by decide : 0 < 1)
    (by rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega)
    (by simpa using hs) (Seventeen.zoom_y (dvd_refl (y K^2)))
  rcases o with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega

end J2.TwentyThree
