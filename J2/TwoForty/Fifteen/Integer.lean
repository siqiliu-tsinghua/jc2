module

public import J2.TwoForty.Fifteen.Degree
public import J2.Discriminant.Ten.End

/-! # Exclusion of all three integer first splits -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.Fifteen
open Polynomial Discriminant

variable {K : Type*} [Field K] {A B T D E F G N W : Polynomial K} {J u L a c : K} {r m n : ℕ}

theorem Rows.integer [CharZero K] {P Q : Plane K} (h : Rows 0 P Q J u L a c) : False := by
  obtain ⟨A,D,j,b,d,v,hm⟩ := h.model
  obtain ⟨σ,hs⟩ := hm.system (by decide) (by decide)
  exact Discriminant.Ten.exclude hs

theorem Rows.cases [CharZero K] {P Q : Plane K} (h : Rows r P Q J u L a c) :
    r = 1 ∨ r = 3 := by
  rcases h.allowed with rfl|hs
  · exact h.integer.elim
  exact hs

end J2.TwoForty.Fifteen
