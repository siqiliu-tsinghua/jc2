module

public import J2.Seven348.Cleared.Rows

/-! # The two sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Twin
open Polynomial Poles Residue
open scoped Classical

open Cleared

variable {K : Type*} [Field K] [IsAlgClosed K] {P Q R : Plane K}
    {f : K[X]} {J : K}

theorem factors (h : Twin P Q R f J) : ∃ M, Sites P Q R f J {1,0} M := by
  apply sites h.toPair
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact h.rightRoot
    exact h.leftRoot
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  exact h.simple _ hz.2 hz.1

end J2.Seven348.Twin
