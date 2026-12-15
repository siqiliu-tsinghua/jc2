module

public import J2.Degree287
public import J2.TwoEightyEight.Table
public import J2.ThreeQuartets.End
public import J2.CommonRow.Octuple
public import J2.TwoEightyEight.Pair
public import J2.TwinNine.End
public import J2.TwoEightyEight.Side
public import J2.ElevenLink.Sixth
public import J2.TwoEightyEight.Nine
public import J2.TwoEightyEight.Triple
public import J2.TwoEightyEight.Eight
public import J2.ElevenLink.Four
public import J2.TwoEightyEight.Seven
public import J2.TwoEightyEight.Eleven
public import J2.TripleTrace.End
public import J2.TwelveOrbit.End
public import J2.TwoEightyEight.Fourteen
public import J2.SeventeenLink.End
public import J2.SixSplit.End
public import J2.FiveOrbit.End
public import J2.CommonRow.Twenty
public import J2.TwoEightyEight.Seventeen
public import J2.Broad.End
public import J2.SexticClock.End

/-! # The Jacobian conjecture through degree 293 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_ninety_four_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 294 ≤ Q.totalDegree := by
  apply h.skip (lo := 288) (hi := 293) h.two_hundred_eighty_eight_le
  apply afterNine_complete
  intro t ht
  rw [to293] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeQuartets.first g
  · exact CommonRow.second g
  · exact TwoEightyEight.third g
  · exact TwinNine.fourth g
  · exact TwoEightyEight.fifth g
  · exact ElevenLink.sixth g
  · exact TwoEightyEight.mixed_row g.centered (by decide)
  · exact TwoEightyEight.mixed_row g.centered (by decide)
  · exact TwoEightyEight.ninth g
  · exact TwoEightyEight.tenth g
  · exact ElevenLink.eleventh g
  · exact TwoEightyEight.twelfth g
  · exact TwoEightyEight.mixed_row g.centered (by decide)
  · exact TwoEightyEight.fourteenth g
  · exact TwoEightyEight.fifteenth g
  · exact TwoEightyEight.sixteenth g.toBranch g.centered.toNormal
  · exact TripleTrace.seventeenth g.toBranch
  · exact TwelveOrbit.eighteenth g.toBranch
  · exact TwoEightyEight.nineteenth g
  · exact SeventeenLink.twentieth g
  · exact SixSplit.twentyFirst g.toBranch
  · exact FiveOrbit.twentySecond g.toBranch
  · exact TwoEightyEight.twentyThird g
  · exact CommonRow.twentyFourth g
  · exact TwoEightyEight.seventeen g
  · exact TwoEightyEight.seventeen g
  · exact TwoEightyEight.twentySeventh g.toBranch g.centered
  · exact Broad.twentyEighth g.toBranch
  exact SexticClock.twentyNinth g.toBranch

theorem jc2_le_293 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 293 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 294 ≤ 293 by decide) (h.two_hundred_ninety_four_le.trans hd)

end J2
