module

public import J2.Degree146
public import J2.OneFortySeven.End

/-! # The Jacobian conjecture through degree 149 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_fifty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 150 ≤ Q.totalDegree :=
  h.skip h.one_hundred_forty_seven_le OneFortySeven.exclude

theorem jc2_le_149 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 149 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 150 ≤ 149 by decide) (h.one_hundred_fifty_le.trans hd)

end J2
