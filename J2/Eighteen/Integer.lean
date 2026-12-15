module

public import J2.Eighteen.Degree
public import J2.Discriminant.Twelve.End

/-! # Eliminating all integral splittings by the degree-twelve recurrence -/

@[expose] public section
noncomputable section
namespace J2.Eighteen
open Discriminant

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K} {J u L a c : K} {r : ℕ}

/-- The three possible positions of the simple root all give the same
degree-twelve differential system. -/
theorem Rows.integer (h : Rows 0 P Q J u L a c) : False := by
  obtain ⟨A,D,j,b,d,v,hm⟩ := h.model
  obtain ⟨σ,hs⟩ := hm.system (by decide) (by decide)
  exact Discriminant.Twelve.exclude hs

theorem Rows.last (h : Rows r P Q J u L a c) : r = 4 := by
  rcases h.allowed with rfl|hr
  · exact h.integer.elim
  exact hr

end J2.Eighteen
