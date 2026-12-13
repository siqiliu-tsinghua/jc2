module

public import J2.Degree159
public import J2.OneSixtyTwo.End

/-! # The Jacobian conjecture through degree 164 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_sixty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 165 ≤ Q.totalDegree :=
  h.skip h.one_hundred_sixty_le OneSixtyTwo.exclude

theorem jc2_le_164 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 164 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 165 ≤ 164 by decide) (h.one_hundred_sixty_five_le.trans hd)

end J2
