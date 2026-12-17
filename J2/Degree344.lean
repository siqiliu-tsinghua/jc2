module

public import J2.Degree339
public import J2.ThreeFortyFour.Table
public import J2.ThreeFortyFour.Four
public import J2.ThreeFortyFour.Seven
public import J2.ThreeFortyFour.Nine
public import J2.ThreeFortyFour.Seventeen
public import J2.ThreeFortyFour.TwentyFour
public import J2.ThreeFortyFour.TwentySix

/-! # The Jacobian conjecture through degree 344 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_forty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 345 ≤ Q.totalDegree := by
  apply h.skip (lo := 340) (hi := 344) h.three_hundred_forty_le
  apply afterNine_complete
  intro t ht
  rw [to344] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact ThreeFortyFour.four g
  · exact ThreeFortyFour.seven g
  · exact ThreeFortyFour.nine g
  · exact ThreeFortyFour.seventeen g
  · exact ThreeFortyFour.twentyFour g
  · exact ThreeFortyFour.twentySix g

theorem jc2_le_344 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 344 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 345 ≤ 344 by decide) (h.three_hundred_forty_five_le.trans hd)

end J2
