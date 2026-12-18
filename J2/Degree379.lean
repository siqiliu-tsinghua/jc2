module

public import J2.Degree377
public import J2.Path.Survivor
public import J2.ThreeSeventyNine.Table
public import J2.Eight378.End
public import J2.Seventeen378.End
public import J2.ThreeSeventyNine.Horizontal
public import J2.NinePair.End
public import J2.ThreeSeventyNine.Seven
public import J2.ThreeSeventyNine.Delay
public import J2.ThreeSeventyNine.Quint
public import J2.Wide378.End
public import J2.Twelve378.End
public import J2.Fifteen378.End
public import J2.Axis378.End

/-! # The Jacobian conjecture through degree 379 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_eighty_le (h : MinBad P Q) : 380 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_seventy_eight_le
    (show Q.totalDegree ≤ 379 by omega)
  rw [Sieve.to379] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeSeventyNine.first g
  · exact hn fun g => ThreeSeventyNine.second g
  · exact hn fun g => ThreeSeventyNine.third g
  · exact hn fun g => ThreeSeventyNine.fourth g
  · exact hn fun g => Eight378.track5 g
  · exact hn fun g => Eight378.track6 g
  · exact hn fun g => ThreeSeventyNine.seventh g
  · exact hn fun g => ThreeSeventyNine.eight g
  · exact hn fun g => ThreeSeventyNine.eight g
  · exact hn fun g => Eight378.track10 g
  · exact hn fun g => Eight378.track10 g
  · exact hn fun g => Eight378.track12 g
  · exact hn fun g => Seventeen378.track13 g
  · exact hn fun g => Seventeen378.track13 g
  · exact hn fun g => Seventeen378.track13 g
  · exact hn fun g => Seventeen378.track13 g
  · exact hn fun g => Seventeen378.track13 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => Eight378.track18 g
  · exact hn fun g => ThreeSeventyNine.twentyFour g
  · exact hn fun g => Wide378.track25 g
  · exact hn fun g => Wide378.track26 g
  · exact hn fun g => Wide378.track27 g
  · exact hn fun g => NinePair.at378 g
  · exact hn fun g => Seventeen378.track29 g
  · exact hn fun g => Twelve378.exclude g
  · exact hn fun g => Fifteen378.exclude g
  · exact hn fun g => Axis378.exclude g.toBranch

theorem jc2_le_379 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 379 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 380 ≤ 379 by decide) (h.three_hundred_eighty_le.trans hd)

end J2
