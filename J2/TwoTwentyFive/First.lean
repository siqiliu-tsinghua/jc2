module

public import J2.TwoTwentyFive.First.Read
public import J2.TwoTwentyFive.First.Layers

/-! # Excluding (125,225) with two truncated powers and six layers -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive

theorem first {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 25 5 9 20 5 5 1 5 4 4) : False := by
  obtain ⟨_,_,_,_,g⟩ := Full.input h
  obtain ⟨_,ht⟩ := g.actual
  obtain ⟨_,_,_,hr⟩ := ht.reduce
  exact hr.contradiction

end J2.TwoTwentyFive
