module

public import J2.Degree335
public import J2.ThreeThirtyNine.Table
public import J2.TwinTriples.Four
public import J2.TripleSeven.Ordinary
public import J2.NineSeven.Quartic
public import J2.NineSeven.Quintic
public import J2.ThreeThirtyNine.ElevenSide
public import J2.ThreeThirtyNine.SeventeenSide
public import J2.ThreeThirtyNine.Quartics
public import J2.ThreeThirtyNine.Quintics
public import J2.SevenTen.Extra
public import J2.ThreeThirtyNine.TwoCenters
public import J2.ThreeThirtyNine.ThreeEight
public import J2.FiveEight.End
public import J2.ThreeThirtyNine.Triple
public import J2.NestedSevens.End
public import J2.DoubleFive.End
public import J2.ThreeThirtyNine.Eleven
public import J2.ThreeThirtyNine.Eighteen
public import J2.TripleTwenty.End
public import J2.Simple34.TwoCycles
public import J2.DoubleNine.End
public import J2.Simple34.Seven
public import J2.Simple34.Ten
public import J2.FourSevens.End
public import J2.ExtraTwentyThree.End
public import J2.OrbitNines.End
public import J2.Mother26.Exclude
public import J2.ThreeThirtyNine.SixCube
public import J2.ThreeThirtyNine.FifthOrbit
public import J2.Single21.End
public import J2.AxisFour.End
public import J2.TwinTwelve.End
public import J2.ThreeThirtyNine.PairEight
public import J2.Fifteen37.End
public import J2.SixteenFive.End
public import J2.NinePair.End

/-! # The Jacobian conjecture through degree 339 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_forty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 340 ≤ Q.totalDegree := by
  apply h.skip (lo := 336) (hi := 339) h.three_hundred_thirty_six_le
  apply afterNine_complete
  intro t ht
  rw [to339] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwinTriples.exclude g
  · exact TripleSeven.exclude g
  · exact NineSeven.four_side g
  · exact NineSeven.five_side g
  · exact ThreeThirtyNine.eleven_side g
  · exact ThreeThirtyNine.seventeen_side g
  · exact ThreeThirtyNine.quartics g
  · exact ThreeThirtyNine.quintics g
  · exact SevenTen.extra g
  · exact ThreeThirtyNine.both g
  · exact ThreeThirtyNine.three_eight g
  · exact FiveEight.exclude g
  · exact NineSeven.four_root g
  · exact NineSeven.five_root g
  · exact ThreeThirtyNine.orbit g
  · exact NestedSevens.exclude g
  · exact DoubleFive.exclude g
  · exact ThreeThirtyNine.double g
  · exact ThreeThirtyNine.simple g
  · exact ThreeThirtyNine.eight g
  · exact ThreeThirtyNine.direct g
  · exact ThreeThirtyNine.eighteen g
  · exact TripleTwenty.exclude g
  · exact Simple34.sixfold g
  · exact DoubleNine.exclude g
  · exact Simple34.seven_orbit g
  · exact Simple34.three_orbits g
  · exact FourSevens.exclude g
  · exact ExtraTwentyThree.exclude g
  · exact ExtraTwentyThree.exclude g
  · exact OrbitNines.exclude g
  · exact Mother26.exclude g
  · exact ThreeThirtyNine.six_orbit g
  · exact ThreeThirtyNine.fifth_orbit g
  · exact Single21.exclude g
  · exact AxisFour.eleven g
  · exact TwinTwelve.exclude g
  · exact ThreeThirtyNine.pair_eight g
  · exact Fifteen37.exclude g
  · exact SixteenFive.exclude g
  · exact NinePair.exclude g

theorem jc2_le_339 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 339 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 340 ≤ 339 by decide) (h.three_hundred_forty_le.trans hd)

end J2
