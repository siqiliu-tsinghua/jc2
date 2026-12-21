module

public import J2.Path.Survivor
public import J2.FourHundred.Table
import J2.Five400.End
import J2.FourHundred.Wide
import J2.FourHundred.FiveProbe
import J2.FourHundred.Isolated
import J2.NineSixteen.End
import J2.FourHundred.Parent
import J2.FourHundred.DoubleCovers
import J2.FourHundred.TripleEight
import J2.FourHundred.Ten
import J2.FourHundred.JointIndex
import J2.FourHundred.Twelve
import J2.FourHundred.SevenAngle
import J2.FourHundred.Thirteen
import J2.FourHundred.FourSide
import J2.Pair400.End
import J2.FourHundred.Nineteen
import J2.FourHundred.Quintuples
import J2.FourHundred.SixthMinor
import J2.FourHundred.TwentyTwo
import J2.FourHundred.FifteenThree
import J2.FourHundred.TwentyFour
import J2.FourHundred.TwentyFive
import J2.FourHundred.EightAngle
import J2.FourHundred.TwentyEight
import J2.FourHundred.TwentyNine
import J2.FourHundred.Index
import J2.FourHundred.Third
import J2.Twelve400.End
import J2.Fourteen400.End
import J2.Sixteen400.End

/-! # No minimal counterexample of degree 400 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_three_hundred_ninety_nine (h : MinBad P Q) (hd : Q.totalDegree ≤ 400) :
    Q.totalDegree ≤ 399 := by
  by_contra! hl
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor (show 400 ≤ Q.totalDegree by omega) hd
  rw [Sieve.to400] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => FourHundred.track1 g
  · exact hn fun g => FourHundred.track2 g
  · exact hn fun g => FourHundred.Five.impossible g
  · exact hn fun g => FourHundred.track4 g
  · exact hn fun g => FourHundred.track5 g
  · exact hn fun g => FourHundred.track6 g
  · exact hn fun g => FourHundred.track7 g
  · exact hn fun g => FourHundred.track8 g
  · exact hn fun g => FourHundred.track9 g
  · exact hn fun g => FourHundred.track10 g
  · exact hn fun g => FourHundred.track11 g
  · exact hn fun g => FourHundred.track12 g
  · exact hn fun g => FourHundred.track13 g
  · exact hn fun g => FourHundred.track14 g
  · exact hn fun g => FourHundred.track15 g
  · exact hn fun g => FourHundred.track16 g
  · exact hn fun g => FourHundred.track17 g
  · exact hn fun g => FourHundred.track17 g
  · exact hn fun g => FourHundred.track19 g
  · exact hn fun g => FourHundred.track20 g
  · exact hn fun g => FourHundred.track21 g
  · exact hn fun g => FourHundred.track22 g
  · exact hn fun g => FourHundred.track23 g
  · exact hn fun g => FourHundred.track24 g
  · exact hn fun g => FourHundred.twentyFiveSix g
  · exact hn fun g => FourHundred.twentyFiveSix g
  · exact hn fun g => FourHundred.track27 g
  · exact hn fun g => FourHundred.track28 g
  · exact hn fun g => FourHundred.track29 g
  · exact hn fun g => FourHundred.track30 g
  · exact hn fun g => FourHundred.track31 g
  · exact hn fun g => FourHundred.track32 g
  · exact hn fun g => FourHundred.track33 g
  · exact hn fun g => FourHundred.track34 g
  · exact hn fun g => FourHundred.track35 g

theorem jc2_400_of_399 (h : JC₂ 399 K) : JC₂ 400 K :=
  jc2_of_no_minBad fun P Q g hd =>
    g.bad (h P Q (max_le (g.ordered.trans (g.le_three_hundred_ninety_nine hd))
      (g.le_three_hundred_ninety_nine hd)) g.keller)

end J2
