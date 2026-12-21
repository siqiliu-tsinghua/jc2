module

public import J2.FourOhFour.Only396
public import J2.ThreeNinetyEight.Last

/-! # The Jacobian conjecture through degree 404 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.four_hundred_five_le (h : MinBad P Q) : 405 ≤ Q.totalDegree := by
  by_contra! hd
  have hq := h.le_three_hundred_ninety_five (h.le_398_of_le_404 (by omega))
  exact (show ¬ 396 ≤ 395 by decide) (h.three_hundred_ninety_six_le.trans hq)

theorem jc2_le_398 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 398 K :=
  jc2_398_of_395 (jc2_le_395 K)

theorem jc2_le_399 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 399 K :=
  jc2_399_of_398 (jc2_le_398 K)

theorem jc2_le_400 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 400 K :=
  jc2_400_of_399 (jc2_le_399 K)

theorem jc2_le_404 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 404 K :=
  jc2_404_of_400 (jc2_le_400 K)

end J2
