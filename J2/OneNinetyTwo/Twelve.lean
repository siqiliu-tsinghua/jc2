module

public import J2.Discriminant.Eight.End

/-! # The twelvefold point with a single satellite at slope one (§2.5) -/

@[expose] public section
namespace J2.OneNinetyTwo

theorem twelve {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 64 2 3 48 16 4 1 16 3 12) : False := by
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := Discriminant.rows h
  obtain ⟨_,_,_,_,_,_,ht⟩ := hr.model
  obtain ⟨σ,hσ⟩ := ht.system (by decide) (by decide)
  exact Discriminant.Eight.exclude hσ

end J2.OneNinetyTwo
