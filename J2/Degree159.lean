module

public import J2.Degree155
public import J2.OneFiftySix.End

/-! # The Jacobian conjecture through degree 159 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_sixty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 160 ≤ Q.totalDegree :=
  h.skip h.one_hundred_fifty_six_le OneFiftySix.exclude

theorem jc2_le_159 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 159 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 160 ≤ 159 by decide) (h.one_hundred_sixty_le.trans hd)

end J2
