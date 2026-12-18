module

public import J2.Wide378.Outer
public import J2.Residue.LinearWeight

/-! # Forward and reverse residues for the diagonal table -/

@[expose] public section
noncomputable section
namespace J2.Wide378
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G S T : Plane K} {f : K[X]} {z t a b J v : K}
    {i j k l N : ℕ}

namespace Column
variable (h : Column k P Q f J)
include h

theorem table (hp : Level (dir 1 1) P 72) : ∃ R, Table P Q R 72 108 1 := by
  have h₁ : Bound (dir 1 (↑(1:ℕ))) P (↑(72:ℕ)*↑(1:ℕ)) := hp
  exact Residue.table ⟨h₁.axis_of_level (by decide),
    by rw [h₁.slice_corner,h.coeff,map_one]⟩ (by decide) (by decide) h₁ (h.guide hp)

theorem read (hs : Table P (G*Q) S 72 N 1) (hi : i ≤ 20) :
    Value P (G*Q) (2*k) 256 i (entry S i 71) := by
  have hz (t : K) : (border P).rootMultiplicity t = 2*f.rootMultiplicity t := by
    rw [h.first,order_pow h.monic.ne_zero]
  have := h.kp
  have := h.ku
  have hw := (hs.forward 256).select_power (z := 0) (k := 2*k) (by rw [hz,h.mark])
    (by omega) (by omega) (i := i) (by omega) (h.source.multiple _) (by
      intro t hn _
      obtain ⟨_,ht⟩ := h.clock
      have := ht.no_resonance t
      have := h.light t hn
      rw [hz]
      constructor
      · omega
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (show (36:ℤ)+i-54 ≤ 2 by omega) (by omega))
      omega)
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hw

theorem first_zero (hp : Level (dir 1 1) P 72) :
    Value P (y K*Q) (2*k) 256 20 0 := by
  obtain ⟨R,ht⟩ := h.table hp
  have h₂ : Bound (dir 1 (↑(1:ℕ))) (y K^1*Q) (↑(1+108:ℕ)*↑(1:ℕ)) := by
    rw [pow_one]
    exact (bound_y K _).mul ht.second
  obtain ⟨S,hs⟩ := Residue.table ht.monic (by decide) (by decide) ht.first h₂
  have he : entry S 20 (72-1) = 0 := by
    by_contra hn
    have hh := hs.reverse 256
    rw [ht.invert_moment] at hh
    have hj := ht.source h.source (by decide) (E' := 36) (F' := 54) rfl rfl
    have hx := hh.power_global (by decide) (i := 18) (by decide)
      ((hs.reverse_entry (i := 20) rfl).trans_ne hn) (hj.multiple _) (by decide)
    omega
  simpa only [pow_one,show entry S 20 71 = 0 from he] using h.read hs (i := 20) (by decide)

end Column

theorem track25 (g : Routed P Q H z 2 3 90 36 90 36 3 1 18 2 21 ⟨90,9,[]⟩) : False := by
  obtain ⟨U,V,f,J,h,hp⟩ := input g.toBranch (by decide) (by decide) (by decide +kernel)
  exact TwentyOne.nonzero (h.at_zero h.mark (by decide)) (h.first_zero hp)

end J2.Wide378
