module

public import J2.ThreeSixty.First
public import J2.ThreeSixty.Angles
public import J2.ThreeSixty.Twelve
public import J2.ThreeSixty.LongFive
public import J2.ThreeSixty.SixteenSplit
public import J2.ThreeSixty.FifthSignal
public import J2.ThreeSixty.SixteenTests
public import J2.ThreeSixty.Sixteen
public import J2.ThreeSixty.ThirdPole
public import J2.ThreeSixty.ThirdSeventeen
public import J2.Bridge360.End
public import J2.Small360.End
public import J2.WideFourteen.End
public import J2.Horiz360.Five
public import J2.Horiz360.Eleven
public import J2.Twin107.End
public import J2.Horiz360.End
public import J2.ThreeSixty.Common

/-! # Removing 24 verified cases from the list at degree 360 -/

@[expose] public section
namespace J2.ThreeSixty
open Sieve

variable {K : Type*} [Field K]

def afterSecond : List Track := [
    track 2 3 112 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩ [28, 28, 28, 28],
    track 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30, 30],
    track 3 5 54 18 33 12 3 1 3 2 7 ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩ [54],
    track 3 4 75 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ [35, 35, 5],
    track 5 8 36 9 36 9 9 2 9 7 2 ⟨36,9,[]⟩ [36],
    track 2 3 105 15 40 10 5 1 10 4 6 ⟨105,15,[(⟨105,15,13,1,15⟩,[5])]⟩ [105],
    track 2 3 100 20 40 10 5 1 10 4 6 ⟨100,20,[(⟨100,20,6,1,20⟩,[10])]⟩ [100],
    track 3 5 54 18 42 15 3 1 3 2 7 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54],
    track 2 3 96 24 44 12 4 1 4 3 7 ⟨96,12,[(⟨96,24,13,3,12⟩,[4])]⟩ [96],
    track 3 4 75 15 45 10 5 1 5 4 9 ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩ [75],
    track 3 5 54 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩ [51, 3],
    track 4 5 56 16 56 16 4 1 8 3 12 ⟨56,8,[]⟩ [56],
    track 2 5 60 12 60 12 6 1 12 5 4 ⟨60,12,[]⟩ [60],
    track 3 5 60 12 60 12 6 1 12 5 5 ⟨60,12,[]⟩ [60],
    track 3 4 72 18 72 18 9 2 18 7 4 ⟨72,18,[]⟩ [72],
    track 3 4 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩ [72],
    track 3 4 72 18 72 18 9 2 18 7 8 ⟨72,18,[]⟩ [72],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 8, 8, 4, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 8, 8, 8],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 4, 4, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 8, 4],
    track 2 3 100 20 76 20 4 1 4 3 7 ⟨76,4,[]⟩ [76, 12, 12],
    track 2 3 96 24 76 20 4 1 4 3 7 ⟨96,12,[(⟨96,24,5,1,12⟩,[4])]⟩ [96],
    track 2 3 90 30 90 30 10 3 30 7 6 ⟨90,30,[]⟩ [90],
    track 2 3 90 30 90 30 10 3 30 7 8 ⟨90,30,[]⟩ [90],
    track 2 3 96 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩ [92, 4]]

set_option Elab.async false in
theorem reduceSecond [CharZero K] [IsAlgClosed K] :
    Reduces K (afterFirst) afterSecond := by
  unfold afterFirst
  unfold afterSecond
  refine remove (fun g => Small360.track1 g) ?_
  refine remove (fun g => Small360.track2 g) ?_
  refine remove (fun g => Small360.track3 g) ?_
  refine remove (fun g => Small360.track4 g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => WideFourteen.exclude g) ?_
  refine remove (fun g => Horiz360.track36 g) ?_
  apply keep
  refine remove (fun g => Horiz360.track41 g) ?_
  refine remove (fun g => Small360.track42 g) ?_
  refine remove (fun g => Small360.track43 g) ?_
  apply keep
  apply keep
  apply keep
  refine remove (fun g => thirdSeventeen g) ?_
  apply keep
  apply keep
  refine remove (fun g => six35 g) ?_
  refine remove (fun g => six45 g) ?_
  refine remove (fun g => Bridge360.exclude g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => tenTwenty g) ?_
  refine remove (fun g => twelveTwenty g) ?_
  refine remove (fun g => thirteenTwenty g) ?_
  refine remove (fun g => fourteenTwenty g) ?_
  refine remove (fun g => sixteenTwenty g) ?_
  refine remove (fun g => Twin107.exclude g) ?_
  refine remove (fun g => Horiz360.track113 g) ?_
  refine remove (fun g => Horiz360.track114 g) ?_
  apply keep
  apply keep
  apply keep
  refine remove (fun g => Small360.track118 g) ?_
  refine remove (fun g => Small360.track119 g) ?_
  refine remove (fun g => ten23 g) ?_
  exact fun _ h => (List.not_mem_nil h).elim

end J2.ThreeSixty
