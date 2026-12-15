module

public import J2.Degree284
public import J2.TwoEightyFive.Table
public import J2.SevenPair.Columns
public import J2.Fourteen.End
public import J2.TwoEightyFive.Third

/-! # The Jacobian conjecture through degree 287 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_eighty_eight_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 288 ≤ Q.totalDegree := by
  apply h.skip (lo := 285) (hi := 287) h.two_hundred_eighty_five_le
  apply afterNine_complete
  intro t ht
  rw [to287] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> intro P Q H z g
  · exact SevenPair.full g.toBranch
  · exact Fourteen.second g.toBranch
  exact TwoEightyFive.third g.toBranch

theorem jc2_le_287 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 287 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 288 ≤ 287 by decide) (h.two_hundred_eighty_eight_le.trans hd)

end J2
