module

public import J2.Degree223
public import J2.TwoTwentyFour.Table
public import J2.TwoTwentyFour.First
public import J2.TwoTwentyFour.Second
public import J2.TwoTwentyFour.Third
public import J2.TwoTwentyFour.Fourth
public import J2.TwoTwentyFour.Fifth
public import J2.TwoTwentyFour.Sixth
public import J2.TwoTwentyFour.Seventh
public import J2.TwoTwentyFour.Eighth

/-! # The Jacobian conjecture through degree 224 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_twenty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 225 ≤ Q.totalDegree := by
  apply h.skip (lo := 224) (hi := 224) h.two_hundred_twenty_four_le
  apply afterNine_complete
  intro t ht
  rw [to224] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoTwentyFour.first g.toBranch
  · exact TwoTwentyFour.second g.toBranch
  · exact TwoTwentyFour.third g.toBranch
  · exact TwoTwentyFour.fourth g.toBranch
  · exact TwoTwentyFour.fifth g.toBranch
  · exact TwoTwentyFour.sixth g.toBranch
  · exact TwoTwentyFour.seventh g.toBranch
  · exact TwoTwentyFour.eighth g.toBranch

theorem jc2_le_224 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 224 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 225 ≤ 224 by decide) (h.two_hundred_twenty_five_le.trans hd)

end J2
