module

public import J2.Degree323
public import J2.ThreeTwentyNine.Table
public import J2.ThreeTwentyNine.Nines
public import J2.ThreeTwentyNine.Pair
public import J2.ThreeTwentyNine.MixedColumn
public import J2.ThreeTwentyNine.Eight
public import J2.ThreeTwentyNine.MixedRow
public import J2.ThreeTwentyNine.Integral
public import J2.ThreeTwentyNine.SlopeFour
public import J2.ThreeTwentyNine.Sixfold
public import J2.ThreeTwentyNine.Eleven
public import J2.ThreeTwentyNine.TwentyOne
public import J2.ThreeTwentyNine.SlopeFive
public import J2.ThreeTwentyNine.Light
public import J2.ThreeTwentyNine.Triple
public import J2.ThreeTwentyNine.Cycles
public import J2.ThreeTwentyNine.Tall
public import J2.ThreeTwentyNine.ExtraOctuple
public import J2.ThreeTwentyNine.Ramified
public import J2.ThreeTwentyNine.Six
public import J2.ThreeTwentyNine.Seven
public import J2.ThreeTwentyNine.Twelve
public import J2.SevenNine.Finish
public import J2.TwinFour.Finish
public import J2.AxisEight.Finish
public import J2.TwentyFold.Finish

/-! # The Jacobian conjecture through degree 329 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_thirty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 330 ≤ Q.totalDegree := by
  apply h.skip (lo := 324) (hi := 329) h.three_hundred_twenty_four_le
  apply afterNine_complete
  intro t ht
  rw [to329] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeTwentyNine.first g
  · exact ThreeTwentyNine.second g
  · exact ThreeTwentyNine.third g
  · exact ThreeTwentyNine.fourth g
  · exact ThreeTwentyNine.fifth g
  · exact SevenNine.branch g.toBranch
  · exact ThreeTwentyNine.seventh g
  · exact TwinFour.branch g
  · exact ThreeTwentyNine.ninth g
  · exact ThreeTwentyNine.ninth g
  · exact ThreeTwentyNine.eleventh g
  · exact ThreeTwentyNine.eleventh g
  · exact ThreeTwentyNine.thirteenth g
  · exact ThreeTwentyNine.fourteenth g
  · exact ThreeTwentyNine.slopeFour g
  · exact ThreeTwentyNine.sixfold g
  · exact ThreeTwentyNine.seventeenth g
  · exact ThreeTwentyNine.eleven g
  · exact ThreeTwentyNine.nineteenth g
  · exact ThreeTwentyNine.slopeFive g
  · exact ThreeTwentyNine.light g
  · exact ThreeTwentyNine.twentySecond g
  · exact AxisEight.branch g.toBranch
  · exact ThreeTwentyNine.cycles g
  · exact ThreeTwentyNine.tall g
  · exact ThreeTwentyNine.tall g
  · exact ThreeTwentyNine.extraOctuple g
  · exact TwentyFold.branch g.toBranch
  · exact ThreeTwentyNine.twentyNinth g
  · exact ThreeTwentyNine.thirtieth g
  · exact ThreeTwentyNine.thirtyFirst g
  · exact ThreeTwentyNine.thirtySecond g
  · exact ThreeTwentyNine.thirtyThird g
  exact ThreeTwentyNine.thirtyFourth g

theorem jc2_le_329 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 329 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 330 ≤ 329 by decide) (h.three_hundred_thirty_le.trans hd)

end J2
