module

public import J2.Degree224
public import J2.TwoTwentyFive.Table
public import J2.TwoTwentyFive.First
public import J2.TwoTwentyFive.Second
public import J2.TwoTwentyFive.Third
public import J2.TwoTwentyFive.Fourth
public import J2.TwoTwentyFive.Eight
public import J2.TwoTwentyFive.Eleven
public import J2.TwoTwentyFive.Ninth
public import J2.TwoTwentyFive.Tenth

/-! # The Jacobian conjecture through degree 227 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_twenty_eight_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 228 ≤ Q.totalDegree := by
  apply h.skip (lo := 225) (hi := 227) h.two_hundred_twenty_five_le
  apply remaining_complete
  intro t ht
  rw [to227] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoTwentyFive.first g.toBranch
  · exact TwoTwentyFive.second g.toBranch
  · exact TwoTwentyFive.third g.toBranch
  · exact TwoTwentyFive.fourth g.toBranch
  · exact TwoTwentyFive.eight g.toBranch g.centered (by rw [to227]; decide +kernel)
  · exact TwoTwentyFive.eight g.toBranch g.centered (by rw [to227]; decide +kernel)
  · exact TwoTwentyFive.eight g.toBranch g.centered (by rw [to227]; decide +kernel)
  · exact TwoTwentyFive.eighth g.toBranch g.centered
  · exact TwoTwentyFive.ninth g.toBranch
  · exact TwoTwentyFive.tenth g.toBranch

theorem jc2_le_227 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 227 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 228 ≤ 227 by decide) (h.two_hundred_twenty_eight_le.trans hd)

end J2
