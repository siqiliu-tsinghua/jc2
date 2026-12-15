module

public import J2.Broad.Exclude
public import J2.Eighteen.Reduction

/-! # The eighteenfold column at degree 288 -/

@[expose] public section
noncomputable section
namespace J2.Broad

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem twentyEighth (h : Branch P Q H z 96 2 3 72 24 4 1 24 3 18) : False := by
  obtain ⟨U,V,s,J,hw⟩ := Eighteen.wide h
  exact exclude hw

end J2.Broad
