module

public import J2.Degree167
public import J2.OneSixtyEight.First
public import J2.Sixfold.End

/-! # The Jacobian conjecture through degree 170 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_seventy_one_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 171 ≤ Q.totalDegree :=
  h.skip (lo := 168) (hi := 170) h.one_hundred_sixty_eight_le
    (OneSixtyEight.finish Sixfold.exclude)

theorem jc2_le_170 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 170 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 171 ≤ 170 by decide) (h.one_hundred_seventy_one_le.trans hd)

end J2
