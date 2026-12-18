module

public import J2.Six350.Two
public import J2.Six350.Three
public import J2.Six350.Five

/-! # The three sextuple branches of degree 350 with denominator seven

For numerators three and five, the cubic trace vanishes at the sextuple point.
The split gives three pairs of simple points or one pair of triple points,
respectively. In each case the terminal residues contradict vanishing.

For numerator two, the quintic trace at the sharp index is nonzero. Lowering
the level then forces a square approximation, excluded by the two triple points.
-/

@[expose] public section
namespace J2.Six350

theorem exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {r : ℕ}
    (h : Branch P Q H z 50 r 7 40 10 5 1 10 4 6) (hr : r = 2 ∨ r = 3 ∨ r = 5) : False := by
  rcases hr with rfl|rfl|rfl
  · exact two h
  · exact three h
  · exact five h

end J2.Six350
