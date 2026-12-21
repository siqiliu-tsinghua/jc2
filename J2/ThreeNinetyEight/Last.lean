module

public import J2.ThreeNinetyEight.Remaining
public import J2.TwentyFour396.End

/-! # No minimal counterexample of degree 396 through 398 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_three_hundred_ninety_five (h : MinBad P Q) (hd : Q.totalDegree ≤ 398) :
    Q.totalDegree ≤ 395 := by
  by_contra! hl
  obtain ⟨_,_,_,_,_,_,g⟩ := h.only_396 (by omega) hd
  exact ThreeNinetyEight.track30 g

theorem jc2_398_of_395 (h : JC₂ 395 K) : JC₂ 398 K := by
  apply jc2_of_no_minBad
  intro P Q g hd
  have hq := g.le_three_hundred_ninety_five hd
  exact g.bad (h P Q (max_le (g.ordered.trans hq) hq) g.keller)

end J2
