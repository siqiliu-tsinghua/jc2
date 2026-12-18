module

public import J2.Twenty345.Six
public import J2.Twenty345.Four
public import J2.Twenty345.Minor

/-! # The four remaining multiplicity profiles among the sixteen clock nodes -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial TwoFiftyFive.Triple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {s : Finset K} {m : K → ℕ}
    {P Q R : Plane K} {f A : K[X]} {u c J : K}

def Remaining (s : Finset K) (m : K → ℕ) : Prop :=
  Shape s m 4 2 4 6 ∨ Shape s m 5 0 5 6 ∨
  Shape s m 5 1 3 7 ∨ Shape s m 5 2 1 8

theorem Input.remaining (h : Input P Q R f J) (a : Column f s m u c A) :
    Remaining s m := by
  have h₄ (ht : num s m 3 = 4) : 2 ≤ num s m 2 := by
    rw [num,a.roots] at ht
    rw [num,a.doubles]
    exact h.four ht
  rcases a.shapes with v|v|v
  · have := h₄ v.triples
    rw [v.doubles] at this
    contradiction
  · have := h₄ v.triples
    rw [v.doubles] at this
    contradiction
  rcases v with v|v|v|v|v|v
  · exact .inl v
  · exact (a.three_doubles v).elim
  · exact .inr (.inl v)
  · exact .inr (.inr (.inl v))
  · exact .inr (.inr (.inr v))
  exact (a.six v).elim

end J2.Twenty345
