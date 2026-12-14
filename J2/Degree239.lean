module

public import J2.Degree233
public import J2.TwoThirtyFour.Table
public import J2.TwoThirtyFour.First
public import J2.TwoThirtyFour.Second

/-! # The Jacobian conjecture through degree 239 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_forty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 240 ≤ Q.totalDegree := by
  apply h.skip (lo := 234) (hi := 239) h.two_hundred_thirty_four_le
  apply remaining_complete
  intro t ht
  rw [to239] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl <;> intro P Q H z g
  · exact TwoThirtyFour.first g
  exact TwoThirtyFour.second g.toBranch

theorem jc2_le_239 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 239 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 240 ≤ 239 by decide) (h.two_hundred_forty_le.trans hd)

end J2
