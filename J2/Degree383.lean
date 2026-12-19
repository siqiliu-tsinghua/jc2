module

public import J2.Degree379
public import J2.Path.Survivor
public import J2.ThreeEightyThree.Table
public import J2.Octuple380.End
public import J2.Nineteen380.Second
public import J2.Sixteen380.End

/-! # The Jacobian conjecture through degree 383 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.three_hundred_eighty_four_le (h : MinBad P Q) : 384 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor h.three_hundred_eighty_le
    (show Q.totalDegree ≤ 383 by omega)
  rw [Sieve.to383] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact hn fun g => Octuple380.exclude g.toBranch
  · exact hn fun g => Nineteen380.second g.toBranch
  · exact hn fun g => Sixteen380.third g
  · exact hn fun g => Sixteen380.fourth g

theorem jc2_le_383 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 383 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 384 ≤ 383 by decide) (h.three_hundred_eighty_four_le.trans hd)

end J2
