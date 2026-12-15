module

public import J2.Degree272
public import J2.TwoSeventyThree.Table
public import J2.TwoSeventyThree.First
public import J2.TwoSeventyThree.Pairs
public import J2.TwoSeventyThree.Eleven
public import J2.ShortNine.End
public import J2.TwoSeventyThree.Wide
public import J2.TwoSeventyThree.Sixth

/-! # The Jacobian conjecture through degree 278 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_seventy_nine_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 279 ≤ Q.totalDegree := by
  apply h.skip (lo := 273) (hi := 278) h.two_hundred_seventy_three_le
  apply afterNine_complete
  intro t ht
  rw [to278] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoSeventyThree.first g
  · exact TwoSeventyThree.second g
  · exact ShortNine.third g
  · exact TwoSeventyThree.fourth g
  · exact TwoSeventyThree.fifth g
  · exact TwoSeventyThree.sixth g
  · exact TwoSeventyThree.seventh g
  exact TwoSeventyThree.eighth g

theorem jc2_le_278 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 278 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 279 ≤ 278 by decide) (h.two_hundred_seventy_nine_le.trans hd)

end J2
