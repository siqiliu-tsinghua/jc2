module

public import J2.Path.Survivor
public import J2.ThreeNinetyNine.Ratios
public import J2.ThreeNinetyNine.Ten
public import J2.Five399.End

/-! # No minimal counterexample of degree 399 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_three_hundred_ninety_eight (h : MinBad P Q) (hd : Q.totalDegree ≤ 399) :
    Q.totalDegree ≤ 398 := by
  by_contra! hl
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor (show 399 ≤ Q.totalDegree by omega) hd
  rw [Sieve.to399] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeNinetyNine.track1 g
  · exact hn fun g => ThreeNinetyNine.track2 g
  · exact hn fun g => ThreeNinetyNine.track3 g
  · exact hn fun g => ThreeNinetyNine.track4 g
  · exact hn fun g => ThreeNinetyNine.track5 g

theorem jc2_399_of_398 (h : JC₂ 398 K) : JC₂ 399 K :=
  jc2_of_no_minBad fun P Q g hd =>
    g.bad (h P Q (max_le (g.ordered.trans (g.le_three_hundred_ninety_eight hd))
      (g.le_three_hundred_ninety_eight hd)) g.keller)

end J2
