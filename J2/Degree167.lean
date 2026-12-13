module

public import J2.Degree164
public import J2.OneSixtyFive.End

/-! # The Jacobian conjecture through degree 167 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_sixty_eight_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 168 ≤ Q.totalDegree :=
  h.skip (lo := 165) (hi := 167) h.one_hundred_sixty_five_le OneSixtyFive.exclude

theorem jc2_le_167 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 167 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 168 ≤ 167 by decide) (h.one_hundred_sixty_eight_le.trans hd)

end J2
