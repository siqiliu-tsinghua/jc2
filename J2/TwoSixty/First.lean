module

public import J2.GD.Double35.Terminal
public import J2.Poles.SwapPower

/-! # The swapped cubic residue at four double points on the 39/13 column -/

@[expose] public section
noncomputable section
namespace J2.TwoSixty
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem first (g : Branch P Q H z 52 3 5 39 13 13 4 13 9 2) : False := by
  obtain ⟨U,V,R,J,h,hu,hv⟩ := Cover.full g (γ := 17) rfl rfl
  obtain ⟨a,ha,hz,hl⟩ := Cover.orbit g
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero g
  obtain ⟨S,t⟩ := h.swap_table (by decide) (by decide) 3
  have he := h.swap_vanish t (G := 624) (H := 1040) (i := 57) (j := 844)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hw : Value (center a V) (center a (U^3)) 10 240 57 0 := by
    refine Cover.orbit_zero (t.forward 240) h.second h.monic h.degree
      ((rootMultiplicity_pos h.monic.ne_zero).mp h₀) (by decide) hv (hu.pow 3)
      (by decide) (a := 1) (by decide) (by decide) (by decide) (by decide) ha (hz a rfl) hz ?_ he
    intro y hy hne
    have ht : (GD.unitLeading (col H)).rootMultiplicity y = 1 := by
      by_cases hy' : y = 0
      · subst y; omega
      have := hl y hy' hne
      omega
    rw [ht]
    exact h.swap_silent (by decide) (by decide) (by decide) (by decide) y
  obtain ⟨G,hG,_⟩ := order_factor h.monic.ne_zero a
  rw [hz a rfl] at hG
  have hh := GD.Double35.terminal h.toFace (hz a rfl) hG hw (by decide)
    (by decide +kernel) (a := 19) (by decide) rfl rfl rfl (by decide)
  exact hh.ne h.jn rfl

end J2.TwoSixty
