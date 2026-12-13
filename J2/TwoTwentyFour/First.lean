module

public import J2.TwoTwentyFour.First.Cubic
public import J2.TwoTwentyFour.First.Rational

/-! # The two terminal triples in the (84,224) crossing -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

theorem first (h : Branch P Q H z 28 3 8 21 7 7 2 7 5 3) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := First.input h
  obtain ⟨_,_,_,_,_,_,_,_,h₁⟩ := g.actual
  obtain ⟨_,_,_,h₂⟩ := h₁.monic
  obtain ⟨U,V,c,d,t,D,E,J,o,h₃⟩ := h₂.normalize
  have he : Check.value (First.inputs U V c d t D E J) First.W = 0 := by
    cases o with
    | false => exact First.Rational.vanish h₃.solution
    | true => exact First.Cubic.vanish h₃.solution
  rw [First.readW] at he
  exact mul_ne_zero h₃.jn h₃.en he

end J2.TwoTwentyFour
