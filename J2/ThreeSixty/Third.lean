module

public import J2.ThreeSixty.Second
public import J2.Cubic90.SixEnd
public import J2.Cubic90.End
public import J2.NestedSix.Input
public import J2.Seven360.Four
public import J2.Seven360.Center
public import J2.Seven360.Double.End
public import J2.Orbit360.End
public import J2.NestedSix.Nine

/-! # Removing 14 verified cases from the list at degree 360 -/

@[expose] public section
namespace J2.ThreeSixty
open Sieve

variable {K : Type*} [Field K]

def afterThird : List Track := [
    track 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30, 30],
    track 3 5 54 18 33 12 3 1 3 2 7 ⟨54,18,[(⟨54,18,7,2,18⟩,[3])]⟩ [54],
    track 3 4 75 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ [35, 35, 5],
    track 5 8 36 9 36 9 9 2 9 7 2 ⟨36,9,[]⟩ [36],
    track 2 3 100 20 40 10 5 1 10 4 6 ⟨100,20,[(⟨100,20,6,1,20⟩,[10])]⟩ [100],
    track 3 5 54 18 42 15 3 1 3 2 7 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54],
    track 2 3 96 24 44 12 4 1 4 3 7 ⟨96,12,[(⟨96,24,13,3,12⟩,[4])]⟩ [96],
    track 3 5 54 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩ [51, 3],
    track 4 5 56 16 56 16 4 1 8 3 12 ⟨56,8,[]⟩ [56],
    track 2 5 60 12 60 12 6 1 12 5 4 ⟨60,12,[]⟩ [60],
    track 3 5 60 12 60 12 6 1 12 5 5 ⟨60,12,[]⟩ [60],
    track 2 3 96 24 76 20 4 1 4 3 7 ⟨96,12,[(⟨96,24,5,1,12⟩,[4])]⟩ [96]]

set_option Elab.async false in
theorem reduceThird [CharZero K] [IsAlgClosed K] :
    Reduces K (afterSecond) afterThird := by
  unfold afterSecond
  unfold afterThird
  refine remove (fun g => Seven360.track8 g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => NestedSix.track21 g) ?_
  apply keep
  apply keep
  apply keep
  refine remove (fun g => NestedSix.track44 g) ?_
  apply keep
  apply keep
  apply keep
  apply keep
  refine remove (fun g => Orbit360.track79 g) ?_
  refine remove (fun g => Orbit360.track81 g) ?_
  refine remove (fun g => Orbit360.track82 g) ?_
  refine remove (fun g => Seven360.track85 g) ?_
  refine remove (fun g => Seven360.track86 g) ?_
  refine remove (fun g => Seven360.track87 g) ?_
  refine remove (fun g => Seven360.track88 g) ?_
  refine remove (fun g => Seven360.track89 g) ?_
  apply keep
  refine remove (fun g => Cubic90.track115 g) ?_
  refine remove (fun g => Cubic90.track116 g) ?_
  refine remove (fun g => Seven360.track117 g) ?_
  exact fun _ h => (List.not_mem_nil h).elim

end J2.ThreeSixty
