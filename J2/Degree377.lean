module

public import J2.Degree374
public import J2.Path.Survivor
public import J2.ThreeSeventySeven.Table
public import J2.ThreeSeventySeven.Eleven
public import J2.ThreeSeventySeven.Nine
public import J2.ThreeSeventySeven.Rows
public import J2.ThreeSeventySeven.Fourteen
public import J2.ThreeSeventySeven.Triple
public import J2.ThreeSeventySeven.Seven
public import J2.Six375.End
public import J2.Eleven375.End
public import J2.Quint375.End
public import J2.Nine375.End
public import J2.Ten375.End
public import J2.Twenty375.End
public import J2.Twelve375.End

/-! # The Jacobian conjecture through degree 377 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_seventy_eight_le (h : MinBad P Q) : 378 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_seventy_five_le
    (show Q.totalDegree ≤ 377 by omega)
  rw [Sieve.to377] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeSeventySeven.first g
  · exact hn fun g => ThreeSeventySeven.seven g
  · exact hn fun g => ThreeSeventySeven.seven g
  · exact hn fun g => ThreeSeventySeven.seven g
  · exact hn fun g => ThreeSeventySeven.fourteen g
  · exact hn fun g => ThreeSeventySeven.fourteen g
  · exact hn fun g => ThreeSeventySeven.fourteen g
  · exact hn fun g => ThreeSeventySeven.eight g
  · exact hn fun g => ThreeSeventySeven.ninth g
  · exact hn fun g => ThreeSeventySeven.ten g
  · exact hn fun g => Six375.exclude g.toBranch
  · exact hn fun g => Nine375.exclude g.toBranch
  · exact hn fun g => Eleven375.exclude g.toBranch
  · exact hn fun g => Twelve375.exclude g.toBranch
  · exact hn fun g => Quint375.exclude g.toBranch
  · exact hn fun g => ThreeSeventySeven.sixteen g
  · exact hn fun g => ThreeSeventySeven.seventeen g
  · exact hn fun g => ThreeSeventySeven.eighteen g
  · exact hn fun g => ThreeSeventySeven.eighteen g
  · exact hn fun g => ThreeSeventySeven.eighteen g
  · exact hn fun g => Ten375.exclude g.toBranch
  · exact hn fun g => Ten375.fifteen g.toBranch
  · exact hn fun g => Twenty375.exclude g

theorem jc2_le_377 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 377 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 378 ≤ 377 by decide) (h.three_hundred_seventy_eight_le.trans hd)

end J2
