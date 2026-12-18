module

public import J2.ThreeFiftyNine.Triple
public import J2.Seven348.Triple.End

/-! # The Jacobian conjecture through degree 359 -/

@[expose] public section
namespace J2

theorem MinBad.three_hundred_sixty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 360 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h.triple359 (by omega)
  exact Seven348.Triple.impossible ht

theorem jc2_le_359 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 359 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 360 ≤ 359 by decide) (h.three_hundred_sixty_le.trans hd)

end J2
