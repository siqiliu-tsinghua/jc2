module

public import J2.Degree227
public import J2.TwoTwentyEight.Table
public import J2.TwoTwentyEight.First
public import J2.TwoTwentyEight.Second

/-! # The Jacobian conjecture through degree 230 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_thirty_one_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 231 ≤ Q.totalDegree := by
  apply h.skip (lo := 228) (hi := 230) h.two_hundred_twenty_eight_le
  apply remaining_complete
  intro t ht
  rw [to230] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoTwentyEight.first g.toBranch
  · exact TwoTwentyEight.second g.toBranch

theorem jc2_le_230 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 230 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 231 ≤ 230 by decide) (h.two_hundred_thirty_one_le.trans hd)

end J2
