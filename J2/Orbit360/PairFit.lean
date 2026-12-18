module

public import J2.Orbit360.PairTable
public import J2.Orbit360.Quadratic

/-! # The square of the fitted conic isolates the axis -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



namespace Quint
variable [CharZero K] [IsAlgClosed K]

theorem Column.axis (h : Column P Q f J)
    (hz : z ≠ 0) (hk : f.rootMultiplicity z = 5)
    (he : z ≠ b) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2 ∨
      f.rootMultiplicity t = 5 ∧ t = b) :
    ∃ G, (border G).eval 0 ≠ 0 ∧ Value Q (G*P^2) 10 512 18 0 := by
  obtain ⟨α,β,hz'⟩ := point h.toFace hk
  have hb : f.rootMultiplicity b = 5 := by
    by_contra hh
    have hv := h.test_one (G := 1) (d := 0) (i := 14) (by simpa using bound_C (dir 1 1) (1:K)) hz hk rfl
      (by decide) (by
        intro t ht hm
        obtain ⟨h₁,rfl⟩ := (hl _ ht).resolve_left hm.not_ge
        exact (hh h₁).elim)
    exact one_ne_zero ((hz'.see (σ := 1) (d := 0) (by decide) (by decide)
      (fun S => ⟨1,by simp⟩) hv).mp rfl)
  have hn : b ≠ 0 := by rintro rfl; rw [h.fixed] at hb; contradiction
  obtain ⟨γ,δ,hb'⟩ := point h.toFace hb
  let t := -(β*(z-b))
  let R := conic z b α γ t
  have hs : β*(z-b)+t = 0 := add_neg_cancel _
  have h₁ := h.test_one (G := R) (d := 2) (i := 16) small hn hb rfl (by decide) (by
    intro u hu hw
    have huu : u = z := by
      by_contra hu'
      exact hu ((hl u hu').resolve_left hw.not_ge).2
    subst u
    exact ⟨hk,fun v hv => (hz'.see (d := 6) (by decide) (by decide) jet hv).mpr hs⟩)
  unfold R at h₁
  rw [swap] at h₁
  have ht : δ*(b-z)+t = 0 := (hb'.see (d := 6) (by decide) (by decide) jet h₁).mp rfl
  refine ⟨R^2,base hz hn,h.test_zero (by
    simpa using (small (z := z) (b := b) (α := α) (γ := γ) (t := t)).pow 2)
    hz hn he hk hb (fun _ hv => hz'.quiet (early hs) hv) ?_⟩
  unfold R
  rw [swap]
  exact fun _ hv => hb'.quiet (early ht) hv

end Quint

end J2.Orbit360
