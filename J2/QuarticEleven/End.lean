module

public import J2.QuarticEleven.Odd

/-! # The degree (112, 308) crossing -/

@[expose] public section
namespace J2.QuarticEleven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem exclude (h : Branch P Q H z 28 4 11 21 7 7 2 7 5 3) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := input h
  obtain ⟨_,_,_,_,_,_,_,_,g₁⟩ := g.actual
  obtain ⟨U,V,c,d,t,D,E,J,g₂⟩ := g₁.normalize
  have he := vanish g₂.solution
  rw [readW] at he
  exact mul_ne_zero g₂.jn g₂.en he

end J2.QuarticEleven
