module

public import J2.Twenty345.Balance.Conflict

/-! # Both degree 345 branches with a group of mass twenty -/

@[expose] public section
namespace J2.Twenty345

theorem exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {k : ℕ}
    (g : Branch P Q H z 115 2 3 95 20 5 1 5 4 k) (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨_,_,_,_,h⟩ := input g hk
  exact Reverse.impossible h

end J2.Twenty345
