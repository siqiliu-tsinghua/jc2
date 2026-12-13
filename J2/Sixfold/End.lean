module

public import J2.Sixfold.Linear.End
public import J2.Sixfold.Quad.End
public import J2.Sixfold.Last.Source
public import J2.Sixfold.Last.Elimination

/-! # The three slopes at the sixfold point in degree 168 -/

@[expose] public section
namespace J2.Sixfold

variable {K : Type*} [Field K] [CharZero K] {P Q H : Plane K} {z : K}

theorem Last.exclude {a c d J t u : K} (h : ThirdInput P Q a c d J t u) : False := by
  obtain ⟨_,_,hh⟩ := Last.make h
  obtain ⟨_,hs⟩ := hh.normal
  exact hs.impossible

theorem exclude [IsAlgClosed K] (h : Branch P Q H z 56 2 3 42 14 7 2 14 5 6) : False := by
  rcases reduction h with ⟨_,_,h₁⟩|⟨_,_,h₂⟩|⟨_,_,_,_,_,_,_,_,h₃⟩
  · exact Linear.exclude h₁
  · exact Quad.exclude h₂
  · exact Last.exclude h₃

end J2.Sixfold
