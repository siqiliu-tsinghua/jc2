module

public import J2.GD.Double35.End

/-! # Both double-root profiles at (135,225) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive
open Polynomial Poles Residue

open GD.Double35

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem third (h : Branch P Q H z 45 3 5 36 9 9 2 9 7 2) : False := by
  obtain ⟨_,_,_,_,g,hu,hv⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,hz,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  by_cases hs : ∀ t, t^2 ≠ a^2 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1
  · exact GD.Double35.single g hu hv ha h₀ hz hs
  push Not at hs
  obtain ⟨b,he,hb⟩ := hs
  have hn : b ≠ 0 := by rintro rfl; omega
  have hd := hl b hn he
  obtain ⟨L,κ,ho,_⟩ := h.positions
  have ht := h.column_positions ho
  apply GD.Double35.two g hu hv ha hn he.symm (by omega)
  intro t hh
  rcases hh with hh|hh
  · exact hz t hh
  have hne : t ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hn (hh.symm.trans (by norm_num))
  rw [ht.order hne,hh,← ht.order hn]
  omega

end J2.TwoTwentyFive
