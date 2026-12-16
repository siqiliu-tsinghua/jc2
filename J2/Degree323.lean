module

public import J2.Degree319
public import J2.ThreeTwentyThree.Table
public import J2.ThreeTwentyThree.First
public import J2.ThreeTwentyThree.Six
public import J2.ThreeTwentyThree.Halves
public import J2.ThreeTwentyThree.Quint
public import J2.ThreeTwentyThree.Orbit
public import J2.ThreeTwentyThree.Conjugates
public import J2.ThreeTwentyThree.Thirteen
public import J2.ThreeTwentyThree.Ten
public import J2.ThreeTwentyThree.Twelve
public import J2.ThreeTwentyThree.Doubles
public import J2.ThreeTwentyThree.Triples
public import J2.ThreeTwentyThree.Extra
public import J2.ThreeTwentyThree.Satellites

/-! # The Jacobian conjecture through degree 323 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_twenty_four_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 324 ≤ Q.totalDegree := by
  apply h.skip (lo := 320) (hi := 323) h.three_hundred_twenty_le
  apply afterNine_complete
  intro t ht
  rw [to323] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeTwentyThree.first g
  · exact ThreeTwentyThree.six g
  · exact ThreeTwentyThree.nineHalves g
  · exact ThreeTwentyThree.twoQuintics g
  · exact ThreeTwentyThree.orbit g
  · exact ThreeTwentyThree.septuples g
  · exact ThreeTwentyThree.thirteen g
  · exact ThreeTwentyThree.ten g
  · exact ThreeTwentyThree.fourthTrace g
  · exact ThreeTwentyThree.fiveDoubles g
  · exact ThreeTwentyThree.doubles g
  · exact ThreeTwentyThree.triples g
  · exact ThreeTwentyThree.fiveTriples g
  exact ThreeTwentyThree.satellites g

theorem jc2_le_323 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 323 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 324 ≤ 323 by decide) (h.three_hundred_twenty_four_le.trans hd)

end J2
