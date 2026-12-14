module

public import J2.Degree254
public import J2.TwoFiftyFive.Table
public import J2.TwoFiftyFive.NineEnd
public import J2.TwoFiftyFive.Eleven
public import J2.TwoFiftyFive.FourEnd
public import J2.TwoFiftyFive.FifteenEnd

/-! # The Jacobian conjecture through degree 255 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_fifty_six_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 256 ≤ Q.totalDegree := by
  apply h.skip (lo := 255) (hi := 255) h.two_hundred_fifty_five_le
  apply afterNine_complete
  intro t ht
  rw [to255] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoFiftyFive.first g.toBranch
  · exact TwoFiftyFive.second g
  · exact TwoFiftyFive.third g.toBranch
  · exact TwoFiftyFive.fourth g.toBranch
  exact TwoFiftyFive.fifth g.toBranch

theorem jc2_le_255 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 255 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 256 ≤ 255 by decide) (h.two_hundred_fifty_six_le.trans hd)

end J2
