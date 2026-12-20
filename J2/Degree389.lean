module

public import J2.Degree384
public import J2.Path.Survivor
public import J2.ThreeEightyNine.Table
public import J2.ThreeEightyNine.Doubles
public import J2.ThreeEightyNine.Triples
public import J2.ThreeEightyNine.SevenMinor
public import J2.ThreeEightyNine.Eighteen
public import J2.ThreeEightyNine.Eights

/-! # The Jacobian conjecture through degree 389 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_ninety_le (h : MinBad P Q) : 390 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_eighty_five_le
    (show Q.totalDegree ≤ 389 by omega)
  rw [Sieve.to389] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeEightyNine.track1 g
  · exact hn fun g => ThreeEightyNine.track2 g
  · exact hn fun g => ThreeEightyNine.track3 g
  · exact hn fun g => ThreeEightyNine.track4 g
  · exact hn fun g => ThreeEightyNine.track5 g

theorem jc2_le_389 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 389 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 390 ≤ 389 by decide) (h.three_hundred_ninety_le.trans hd)

end J2
