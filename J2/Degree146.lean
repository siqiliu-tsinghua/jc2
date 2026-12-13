module

public import J2.Degree143
public import J2.OneFortyFour.End

/-! # The Jacobian conjecture through degree 146 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_forty_seven_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 147 ≤ Q.totalDegree :=
  h.skip h.one_hundred_forty_four_le OneFortyFour.exclude

theorem jc2_le_146 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 146 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 147 ≤ 146 by decide) (h.one_hundred_forty_seven_le.trans hd)

end J2
