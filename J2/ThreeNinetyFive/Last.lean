module

public import J2.Path.Survivor
public import J2.ThreeNinetyFive.Table
public import J2.ThreeNinetyFive.Conjugate
public import J2.ThreeNinetyFive.ShortAngles
public import J2.ThreeNinetyFive.ThreeOrbit
public import J2.ThreeNinetyFive.Doubles
public import J2.ThreeNinetyFive.Sevens
public import J2.TriplePair392.End
public import J2.Sixfold392.End
public import J2.ThreeNinetyFive.Triples
public import J2.Fourteen392.Pair
public import J2.ThreeNinetyFive.Ten
public import J2.Fourteen392.Last

/-! # No minimal counterexample of degree 392 through 395 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.le_three_hundred_ninety_one (h : MinBad P Q) (hd : Q.totalDegree ≤ 395) :
    Q.totalDegree ≤ 391 := by
  by_contra! hl
  obtain ⟨t,ht,hn,_,_⟩ := h.survivor (show 392 ≤ Q.totalDegree by omega) hd
  rw [Sieve.to395] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hn fun g => ThreeNinetyFive.track1 g
  · exact hn fun g => ThreeNinetyFive.track2 g
  · exact hn fun g => ThreeNinetyFive.track3 g
  · exact hn fun g => ThreeNinetyFive.track4 g
  · exact hn fun g => ThreeNinetyFive.track5 g
  · exact hn fun g => ThreeNinetyFive.track6 g
  · exact hn fun g => ThreeNinetyFive.track7 g
  · exact hn fun g => ThreeNinetyFive.track8 g
  · exact hn fun g => ThreeNinetyFive.track9 g
  · exact hn fun g => ThreeNinetyFive.track10 g
  · exact hn fun g => ThreeNinetyFive.track11 g
  · exact hn fun g => ThreeNinetyFive.track12 g

theorem jc2_395_of_391 (h : JC₂ 391 K) : JC₂ 395 K :=
  jc2_of_no_minBad fun P Q g hd =>
    g.bad (h P Q (max_le (g.ordered.trans (g.le_three_hundred_ninety_one hd))
      (g.le_three_hundred_ninety_one hd)) g.keller)

end J2
