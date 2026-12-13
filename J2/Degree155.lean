module

public import J2.Degree149
public import J2.OneFifty.End

/-! # The Jacobian conjecture through degree 155 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_fifty_six_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 156 ≤ Q.totalDegree :=
  h.skip h.one_hundred_fifty_le OneFifty.exclude

theorem jc2_le_155 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 155 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 156 ≤ 155 by decide) (h.one_hundred_fifty_six_le.trans hd)

end J2
