module

public import J2.TwentyOne.Outside
public import J2.Residue.Select

/-! # The first weighted moment vanishes by degree at the opposite end -/

@[expose] public section
noncomputable section
namespace J2.TwentyOne
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N : ℕ} {w : Weight} {L : ℤ}
variable [CharZero K] [IsAlgClosed K]

theorem Column.zero (h : Column P Q f J) (hp : Level (dir 1 1) P 54) :
    Value P (y K*Q) 42 256 20 0 := by
  have hq := h.guide hp
  have h₁ : Bound (dir 1 (↑(1:ℕ))) P (↑(54:ℕ)*↑(1:ℕ)) := hp
  obtain ⟨R,ht⟩ := table (n := 81) ⟨h₁.axis_of_level (by decide),
    by rw [h₁.slice_corner,h.coeff,map_one]⟩ (by decide) (by decide) h₁ hq
  have h₂ : Bound (dir 1 (↑(1:ℕ))) (y K^1*Q) (↑(1+81:ℕ)*↑(1:ℕ)) := by
    rw [pow_one]
    exact (bound_y K _).mul ht.second
  obtain ⟨S,hs⟩ := table ht.monic (by decide) (by decide) h₁ h₂
  have he : entry S 20 (54-1) = 0 := by
    by_contra hn
    have hh := hs.reverse 256
    rw [ht.invert_moment] at hh
    have hj := ht.source h.source (by decide) (E' := 18) (F' := 27) rfl rfl
    have hx := hh.power_global (by decide) (i := 9) (by decide)
      ((hs.reverse_entry (i := 20) rfl).trans_ne hn) (hj.multiple _) (by decide)
    omega
  have hz (t : K) : (border P).rootMultiplicity t = 2*f.rootMultiplicity t := by
    rw [h.first,order_pow h.monic.ne_zero]
  have hw := (hs.forward 256).select_power (z := 0) (k := 42) (by rw [hz,h.mark])
    (by decide) (by decide) (i := 20) (by decide) (h.source.multiple _) (by
      intro t hn _
      have := Cover.two_orders h.monic.ne_zero hn
      rw [h.mark,h.degree] at this
      rw [hz]
      constructor <;> omega)
  simpa only [he,pow_one,center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw

end J2.TwentyOne
