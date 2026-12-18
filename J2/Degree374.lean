module

public import J2.Degree360
public import J2.Path.Survivor
public import J2.ThreeSixtyNine.Table
public import J2.Four363.End
public import J2.Triple364Axis.End
public import J2.Integral364.End
public import J2.ThreeSixtyNine.Doubles
public import J2.Orbit363.End
public import J2.Octuple363.End
public import J2.Triple364.End
public import J2.ThreeSeventyFour.Table
public import J2.Eleven372.End

/-! # The Jacobian conjecture through degree 374 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_seventy_le (h : MinBad P Q) : 370 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_sixty_one_le
    (show Q.totalDegree ≤ 369 by omega)
  rw [Sieve.to369] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => Four363.exclude g.toBranch
  · exact hn fun g => Octuple363.exclude g
  · exact hn fun g => Triple364.exclude g
  · exact hn fun g => Triple364Axis.fourth g.toBranch
  · exact hn fun g => Triple364Axis.fifth g.toBranch
  · exact hn fun g => Integral364.exclude g.toBranch
  · exact hn fun g => Orbit363.track7 g
  · exact hn fun g => Orbit363.track8 g
  · exact hn fun g => ThreeSixtyNine.ninth g

theorem MinBad.three_hundred_seventy_five_le (h : MinBad P Q) : 375 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_seventy_le
    (show Q.totalDegree ≤ 374 by omega)
  rw [Sieve.to374] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact hn fun g => Eleven372.exclude g

theorem jc2_le_374 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 374 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 375 ≤ 374 by decide) (h.three_hundred_seventy_five_le.trans hd)

end J2
