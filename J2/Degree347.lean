module

public import J2.ThreeFortyNine.Remaining

/-! # The Jacobian conjecture through degree 347 -/

@[expose] public section
namespace J2

theorem MinBad.three_hundred_forty_eight_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 348 ≤ Q.totalDegree := by
  by_contra! hd
  have := (h.remaining349 (by omega)).2.1
  omega

theorem jc2_le_347 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 347 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 348 ≤ 347 by decide) (h.three_hundred_forty_eight_le.trans hd)

end J2
