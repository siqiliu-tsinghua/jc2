module

public import J2.Degree314
public import J2.ThreeNineteen.Table
public import J2.ThreeNineteen.Direct
public import J2.ThreeNineteen.Links
public import J2.ThreeNineteen.Quartic
public import J2.ThreeNineteen.Quint
public import J2.ThreeNineteen.Seven
public import J2.ThreeNineteen.Transfer
public import J2.ThreeNineteen.Twelve
public import J2.ThreeSevens.Delay
public import J2.NineSides.Index
public import J2.NineSides.Amplitudes
public import J2.TwoQuintics.End
public import J2.SevenTen.End
public import J2.TripleDoubles.Conflict
public import J2.WideNine.Paths
public import J2.LightRows.Fifteen
public import J2.LightRows.Doubles
public import J2.Octuple.Finish
public import J2.SixPair.End

/-! # The Jacobian conjecture through degree 319 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_twenty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 320 ≤ Q.totalDegree := by
  apply h.skip (lo := 315) (hi := 319) h.three_hundred_fifteen_le
  apply afterNine_complete
  intro t ht
  rw [to319] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeNineteen.first g
  · exact ThreeNineteen.second g
  · exact ThreeNineteen.third g
  · exact ThreeSevens.fourth g
  · exact ThreeNineteen.fifth g
  · exact ThreeNineteen.sixth g
  · exact NineSides.seventh g
  · exact NineSides.eighth g
  · exact ThreeNineteen.ninth g
  · exact TwoQuintics.tenth g
  · exact SevenTen.eleventh g
  · exact ThreeNineteen.twelfth g
  · exact ThreeNineteen.pair g
  · exact ThreeNineteen.pair g
  · exact ThreeNineteen.fifteenth g
  · exact TripleDoubles.sixteenth g
  · exact ThreeNineteen.seventeenth g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.seventeen g
  · exact ThreeNineteen.eight g
  · exact ThreeNineteen.eight g
  · exact ThreeNineteen.eight g
  · exact ThreeNineteen.eight g
  · exact ThreeNineteen.eight g
  · exact ThreeNineteen.eight g
  · exact WideNine.thirtieth g
  · exact LightRows.thirtyFirst g
  · exact LightRows.thirtySecond g
  · exact LightRows.thirtyThird g
  · exact WideNine.thirtyFourth g
  · exact Octuple.thirtyFifth g
  exact SixPair.thirtySixth g

theorem jc2_le_319 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 319 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 320 ≤ 319 by decide) (h.three_hundred_twenty_le.trans hd)

end J2
