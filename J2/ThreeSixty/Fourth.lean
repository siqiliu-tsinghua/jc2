module

public import J2.ThreeSixty.Third
public import J2.NestedSix.End
public import J2.Seven360.Side.End
public import J2.EighthRoot360.End
public import J2.Split360.Sixteen
public import J2.Orbit360.FiveEight
public import J2.Orbit360.Four
public import J2.Seven360.Cubic.Fifteen

/-! # Removing 8 verified cases from the list at degree 360 -/

@[expose] public section
namespace J2.ThreeSixty
open Sieve

variable {K : Type*} [Field K]

def afterFourth : List Track := [
    track 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30, 30],
    track 3 5 54 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩ [51, 3],
    track 3 5 60 12 60 12 6 1 12 5 5 ⟨60,12,[]⟩ [60],
    track 2 3 96 24 76 20 4 1 4 3 7 ⟨96,12,[(⟨96,24,5,1,12⟩,[4])]⟩ [96]]

set_option Elab.async false in
theorem reduceFourth [CharZero K] [IsAlgClosed K] :
    Reduces K (afterThird) afterFourth := by
  unfold afterThird
  unfold afterFourth
  apply keep
  refine remove (fun g => Seven360.track11 g) ?_
  refine remove (fun g => Split360.track16 g) ?_
  refine remove (fun g => Orbit360.track17 g) ?_
  refine remove (fun g => NestedSix.track22 g) ?_
  refine remove (fun g => Seven360.track24 g) ?_
  refine remove (fun g => Seven360.track40 g) ?_
  apply keep
  refine remove (fun g => EighthRoot360.exclude g.toBranch) ?_
  refine remove (fun g => Orbit360.track59 g) ?_
  apply keep
  apply keep
  exact fun _ h => (List.not_mem_nil h).elim

end J2.ThreeSixty
