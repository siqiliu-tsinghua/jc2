module

public import J2.ThreeSixty.Fourth
public import J2.Seven360.Cubic.End
public import J2.Orbit360.Five
public import J2.Split360.End
public import J2.Seven360.Fourth.End

/-! # Removing 4 verified cases from the list at degree 360 -/

@[expose] public section
namespace J2.ThreeSixty
open Sieve

variable {K : Type*} [Field K]

def afterLast : List Track := []

set_option Elab.async false in
theorem reduceLast [CharZero K] [IsAlgClosed K] :
    Reduces K (afterFourth) afterLast := by
  unfold afterFourth
  unfold afterLast
  refine remove (fun g => Split360.track9 g) ?_
  refine remove (fun g => Seven360.track50 g) ?_
  refine remove (fun g => Orbit360.track60 g) ?_
  refine remove (fun g => Seven360.track90 g) ?_
  exact fun _ h => (List.not_mem_nil h).elim

end J2.ThreeSixty
