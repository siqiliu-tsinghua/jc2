module

public import J2.Degree269
public import J2.TwoSeventy.Table
public import J2.TwoSeventy.Seven
public import J2.UnitGap.End
public import J2.TwoSeventy.Fifteen
public import J2.TwentyOne.End
public import J2.DoubleSix.End
public import J2.LongSeventeen.End

/-! # The Jacobian conjecture through degree 272 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_seventy_three_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 273 ≤ Q.totalDegree := by
  apply h.skip (lo := 270) (hi := 272) h.two_hundred_seventy_le
  apply afterNine_complete
  intro t ht
  rw [to272] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoSeventy.first g
  · exact TwoSeventy.second g
  · exact TwoSeventy.third g
  · exact TwoSeventy.fourth g
  · exact UnitGap.fifth g
  · exact UnitGap.sixth g
  · exact TwentyOne.seventh g
  · exact LongSeventeen.eighth g
  · exact TwoSeventy.ninth g
  · exact TwoSeventy.tenth g
  exact DoubleSix.eleventh g

theorem jc2_le_272 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 272 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 273 ≤ 272 by decide) (h.two_hundred_seventy_three_le.trans hd)

end J2
