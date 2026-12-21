module

public import J2.ThreeNinetyNine.Last
public import J2.FourHundred.Last
public import J2.FourOhFour.Last

/-! # Reduction of the degree 404 bound to degree 398 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_398_of_le_404 (h : MinBad P Q) (hd : Q.totalDegree ≤ 404) :
    Q.totalDegree ≤ 398 :=
  h.le_three_hundred_ninety_eight (h.le_three_hundred_ninety_nine (h.le_four_hundred hd))

theorem jc2_404_of_398 (h : JC₂ 398 K) : JC₂ 404 K :=
  jc2_404_of_400 (jc2_400_of_399 (jc2_399_of_398 h))

end J2
