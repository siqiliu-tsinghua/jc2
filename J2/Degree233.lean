module

public import J2.Degree230
public import J2.TwoThirtyOne.Table
public import J2.TwoThirtyOne.End

/-! # The Jacobian conjecture through degree 233 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_thirty_four_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 234 ≤ Q.totalDegree := by
  apply h.skip (lo := 231) (hi := 233) h.two_hundred_thirty_one_le
  apply remaining_complete
  intro t ht
  rw [to233] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoThirtyOne.first g.toBranch
  · exact TwoThirtyOne.second g.toBranch
  · exact TwoThirtyOne.third g.toBranch

theorem jc2_le_233 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 233 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 234 ≤ 233 by decide) (h.two_hundred_thirty_four_le.trans hd)

end J2
