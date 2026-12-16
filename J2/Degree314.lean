module

public import J2.Degree311
public import J2.ThreeFourteen.Table
public import J2.ThreeFourteen.First
public import J2.TwentyThree.End
public import J2.FourSix.Input

/-! # The Jacobian conjecture through degree 314 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_fifteen_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 315 ≤ Q.totalDegree := by
  apply h.skip (lo := 312) (hi := 314) h.three_hundred_twelve_le
  apply afterNine_complete
  intro t ht
  rw [to314] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeFourteen.first g
  · exact TwentyThree.at312 g.toBranch
  exact FourSix.exclude g

theorem jc2_le_314 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 314 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 315 ≤ 314 by decide) (h.three_hundred_fifteen_le.trans hd)

end J2
