module

public import J2.Degree389
public import J2.ThreeNinetyOne.Remaining
public import J2.ThreeNinetyOne.Eleven.Last
public import J2.ThreeNinetyFive.Last

/-! # The Jacobian conjecture through degree 395 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_ninety_two_le (h : MinBad P Q) : 392 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨_,_,_,_,_,_,g⟩ := h.only_390 h.three_hundred_ninety_le (by omega)
  exact ThreeNinetyOne.track11 g

theorem jc2_le_391 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 391 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 392 ≤ 391 by decide) (h.three_hundred_ninety_two_le.trans hd)

theorem MinBad.three_hundred_ninety_six_le (h : MinBad P Q) : 396 ≤ Q.totalDegree := by
  by_contra! hd
  exact (show ¬ 392 ≤ 391 by decide)
    (h.three_hundred_ninety_two_le.trans (h.le_three_hundred_ninety_one (by omega)))

theorem jc2_le_395 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 395 K :=
  jc2_395_of_391 (jc2_le_391 K)

end J2
