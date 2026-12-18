module

public import J2.Degree359
public import J2.ThreeSixty.Last
public import J2.Path.Survivor

/-! # The Jacobian conjecture through degree 360 -/

@[expose] public section
namespace J2

theorem MinBad.three_hundred_sixty_one_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 361 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_sixty_le
    (show Q.totalDegree ≤ 360 by omega)
  have a := ThreeSixty.reduceFirst t ht hn
  have b := ThreeSixty.reduceSecond t a hn
  have c := ThreeSixty.reduceThird t b hn
  have d := ThreeSixty.reduceFourth t c hn
  exact List.not_mem_nil (ThreeSixty.reduceLast t d hn)

theorem jc2_le_360 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 360 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 361 ≤ 360 by decide) (h.three_hundred_sixty_one_le.trans hd)

end J2
