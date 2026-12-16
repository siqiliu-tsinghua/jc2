module

public import J2.Degree299
public import J2.ThreeHundred.Table
public import J2.ThreeHundred.Covers
public import J2.ThreeHundred.Eleven
public import J2.ThreeHundred.Nines
public import J2.ThreeHundred.Wide
public import J2.ThreeHundred.Fourteen
public import J2.ThreeHundred.ElevenPlace
public import J2.ThreeHundred.FivePlace
public import J2.ThreeHundred.PairColumns
public import J2.Six56.Column
public import J2.ThreeHundred.Doubles
public import J2.FiveGap.Probe
public import J2.ThreeHundred.SevenGap
public import J2.ThreeHundred.FourSplit
public import J2.ThreeHundred.MovingSeven
public import J2.ThreeHundred.RamifiedNine
public import J2.ExtraSeven.End
public import J2.OddAngle.Eleven
public import J2.SixOrbits.End
public import J2.NineBranches.End
public import J2.TwinTriples.End
public import J2.TwinFives.Long
public import J2.QuarticSeven.End
public import J2.Twelve.End
public import J2.MixedRows.End

/-! # The Jacobian conjecture through degree 300 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_one_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 301 ≤ Q.totalDegree := by
  apply h.skip (lo := 300) (hi := 300) h.three_hundred_le
  apply afterNine_complete
  intro t ht
  rw [to300] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact FiveGap.impossible g
  · exact ThreeHundred.second g
  · exact ThreeHundred.third g
  · exact ThreeHundred.fourth g
  · exact ThreeHundred.fifth g
  · exact Six56.impossible g.toBranch
  · exact ThreeHundred.seventh g
  · exact ThreeHundred.eighth g
  · exact ThreeHundred.ninth g
  · exact ThreeHundred.tenth g
  · exact ThreeHundred.tenth g
  · exact ThreeHundred.tenth g
  · exact ThreeHundred.thirteenth g
  · exact ThreeHundred.fourteenth g
  · exact ThreeHundred.fifteenth g
  · exact ThreeHundred.sixteenth g
  · exact ThreeHundred.seventeenth g
  · exact ThreeHundred.seventeenth g
  · exact ThreeHundred.nineteenth g
  · exact QuarticSeven.impossible g.toBranch
  · exact ThreeHundred.twentyFirst g
  · exact ThreeHundred.twentyFirst g
  · exact ThreeHundred.twentyThird g
  · exact SixOrbits.impossible g.toBranch
  · exact NineBranches.impossible g.toBranch
  · exact ThreeHundred.twentySixth g
  · exact ThreeHundred.twentySeventh g
  · exact ThreeHundred.twentySeventh g
  · exact ThreeHundred.twentyNinth g
  · exact TwinTriples.impossible g.toBranch
  · exact TwinFives.short_column g.toBranch
  · exact ThreeHundred.thirtySecond g
  · exact ExtraSeven.impossible g.toBranch g.centered.toNormal
  · exact TwinFives.long_column g.toBranch
  · exact Twelve.impossible g.toBranch
  · exact OddAngle.thirteen_column g.toBranch
  · exact OddAngle.fourteen_column g.toBranch
  exact MixedRows.impossible g.toBranch

theorem jc2_le_300 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 300 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 301 ≤ 300 by decide) (h.three_hundred_one_le.trans hd)

end J2
