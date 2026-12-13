module

public import J2.OneTwentySix.Proof.End

/-! # Exclusion of the degree (84,126) branch -/

@[expose] public section
namespace J2.OneTwentySix

theorem exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Branch P Q H z 42 2 3 35 7 7 1 14 6 5) : False := by
  obtain ⟨_,_,_,_,hz,hj,hp,hq,he⟩ := input h
  obtain ⟨_,_,w⟩ := trim hp hq hz hj he
  exact Proof.impossible w.solution

end J2.OneTwentySix
