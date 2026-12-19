module

public import J2.Degree383
public import J2.Path.Survivor
public import J2.ThreeEightyFour.Table
public import J2.High384.End
public import J2.ThreeEightyFour.First
public import J2.ThreeEightyFour.Second
public import J2.ThreeEightyFour.Third
public import J2.ThreeEightyFour.Fourth
public import J2.ThreeEightyFour.Fifth
public import J2.ThreeEightyFour.Sixth
public import J2.ThreeEightyFour.Triad
public import J2.ThreeEightyFour.Eleven
public import J2.ThreeEightyFour.Ninth
public import J2.ThreeEightyFour.Quintic
public import J2.ThreeEightyFour.Eight
public import J2.ThreeEightyFour.Twenty
public import J2.ThreeEightyFour.Double
public import J2.ThreeEightyFour.Seventeen
public import J2.ThreeEightyFour.Eighteen
public import J2.ThreeEightyFour.Nineteen
public import J2.ThreeEightyFour.FourOrbitEnd
public import J2.ThreeEightyFour.TwentyFour
public import J2.ThreeEightyFour.Atlas
public import J2.ThreeEightyFour.TwentySix
public import J2.ThreeEightyFour.Half
public import J2.ThreeEightyFour.TwentyNine
public import J2.ThreeEightyFour.Thirty

/-! # The Jacobian conjecture through degree 384 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_eighty_five_le (h : MinBad P Q) : 385 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_eighty_four_le
    (show Q.totalDegree ≤ 384 by omega)
  rw [Sieve.to384] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeEightyFour.track1 g
  · exact hn fun g => ThreeEightyFour.track2 g
  · exact hn fun g => ThreeEightyFour.track3 g
  · exact hn fun g => ThreeEightyFour.track4 g
  · exact hn fun g => ThreeEightyFour.track5 g
  · exact hn fun g => ThreeEightyFour.track6 g
  · exact hn fun g => ThreeEightyFour.track07 g
  · exact hn fun g => ThreeEightyFour.track8 g
  · exact hn fun g => ThreeEightyFour.track9 g
  · exact hn fun g => ThreeEightyFour.track10 g
  · exact hn fun g => ThreeEightyFour.track11 g
  · exact hn fun g => ThreeEightyFour.track12 g
  · exact hn fun g => ThreeEightyFour.track13 g
  · exact hn fun g => ThreeEightyFour.track14 g
  · exact hn fun g => ThreeEightyFour.track15 g
  · exact hn fun g => ThreeEightyFour.track16 g
  · exact hn fun g => ThreeEightyFour.track17 g
  · exact hn fun g => ThreeEightyFour.track18 g
  · exact hn fun g => ThreeEightyFour.track19 g
  · exact hn fun g => ThreeEightyFour.track20 g
  · exact hn fun g => High384.track21 g
  · exact hn fun g => High384.track22 g
  · exact hn fun g => High384.track23 g
  · exact hn fun g => ThreeEightyFour.track24 g
  · exact hn fun g => ThreeEightyFour.track25 g
  · exact hn fun g => ThreeEightyFour.track26 g
  · exact hn fun g => ThreeEightyFour.track27 g
  · exact hn fun g => ThreeEightyFour.track28 g
  · exact hn fun g => ThreeEightyFour.track29 g
  · exact hn fun g => ThreeEightyFour.track30 g

theorem jc2_le_384 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 384 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 385 ≤ 384 by decide) (h.three_hundred_eighty_five_le.trans hd)

end J2
