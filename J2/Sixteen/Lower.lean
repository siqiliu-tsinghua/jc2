module

public import J2.FiveSimple.Exclude

/-! # Reduction of both fivefold graphs to total degrees forty and sixty -/

@[expose] public section
noncomputable section
namespace J2.Sixteen
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f L : K[X]} {i j q : ℕ}
    {b : K} {a d e k n m N : ℕ}

theorem Fifth.late (h : Fifth P Q R H f L J b) (hr : Reverse P) : entry R 21 39 ≠ 0 := by
  intro hz
  obtain ⟨hl,⟨S,hs⟩,g,hg⟩ := h.early hr hz
  exact FiveSimple.impossible hs h.orbits (GD.unit_monic (h.split.col_ne h.tie.bp)) hl hg

theorem Fifth.lower (g : Fifth P Q R H f L J b) :
    ∃ U V T, Fifth U V T H f L J b ∧ Level (dir 1 1) U 40 := by
  obtain ⟨P,Q,R,h,hp|hr⟩ := g.exterior
  · exact ⟨P,Q,R,h,hp⟩
  let A (U V : Plane K) := ∃ T, Fifth U V T H f L J b
  obtain ⟨U,V,⟨T,t⟩,hu⟩ := h.table.equality_lower (by decide) h.source (by decide)
    (G := 200) (H := 300) rfl rfl (by decide) (h.late hr) (d := 105) rfl (by decide)
    (l := 1) rfl A ⟨R,h⟩ (by
      rintro U V i z hi hi' ⟨T,t⟩
      exact ⟨_,t.shear hi hi' z⟩)
    (k := 6) (by decide) (by decide) h.table.first
  exact ⟨U,V,T,t,hu⟩

end J2.Sixteen
