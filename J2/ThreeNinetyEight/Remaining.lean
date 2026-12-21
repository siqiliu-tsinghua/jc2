module

public import J2.Path.Survivor
public import J2.ThreeNinetyEight.Table
import J2.ThreeNinetyEight.PairedFour
import J2.ThreeNinetyEight.Four
import J2.ThreeNinetyEight.Ratios
import J2.ThreeNinetyEight.ShortAngles
import J2.ThreeNinetyEight.Eight
import J2.ThreeNinetyEight.Octuple
import J2.ThreeEights.End
import J2.ThreeNinetyEight.Parent
import J2.ThreeNinetyEight.Shifted
import J2.ThreeNinetyEight.Twelve
import J2.ThreeNinetyEight.Marked
import J2.ThreeNinetyEight.Fourteen
import J2.ThreeNinetyEight.Fractional
import J2.ThreeNinetyEight.MixedRow
import J2.ThreeNinetyEight.Nineteen
import J2.ThreeNinetyEight.Fives
import J2.ThreeNinetyEight.Seventeen
import J2.ThreeNinetyEight.Pair
import J2.ThreeNinetyEight.EightLight
import J2.ThreeNinetyEight.SeventeenThird
import J2.ThreeNinetyEight.ThirtyFour
import J2.ThreeNinetyEight.EightBox
import J2.ThreeNinetyEight.Index
import J2.ThreeNinetyEight.JointIndex
import J2.ThreeNinetyEight.ThirtyNine
import J2.ThreeNinetyEight.Forty
import J2.ThreeNinetyEight.EightThirty
import J2.ThreeNinetyEight.ElevenMixed
import J2.ThreeNinetyEight.TwoRows
import J2.ThreeNinetyEight.FortySix
import J2.ThreeNinetyEight.FortySeven
import J2.ThreeNinetyEight.FortyEight
import J2.ThreeNinetyEight.FortyNine
import J2.ThreeNinetyEight.Fifty
import J2.ThreeNinetyEight.FiftyOne
import J2.ThreeNinetyEight.FiftyTwo

/-! # The remaining degree pair and route in the range 396–398 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.only_396 (h : MinBad P Q) (hl : 396 ≤ Q.totalDegree)
    (hd : Q.totalDegree ≤ 398) :
    P.totalDegree = 297 ∧ Q.totalDegree = 396 ∧
      ∃ (U V H : Plane K) (z : K), Routed U V H z 3 4 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩ := by
  obtain ⟨t,ht,hn,hP,hQ⟩ := h.survivor hl hd
  rw [Sieve.to398] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl
  · exact (hn fun g => ThreeNinetyEight.track1 g).elim
  · exact (hn fun g => ThreeNinetyEight.track2 g).elim
  · exact (hn fun g => ThreeNinetyEight.track3 g).elim
  · exact (hn fun g => ThreeNinetyEight.track4 g).elim
  · exact (hn fun g => ThreeNinetyEight.track5 g).elim
  · exact (hn fun g => ThreeNinetyEight.track6 g).elim
  · exact (hn fun g => ThreeNinetyEight.track7 g).elim
  · exact (hn fun g => ThreeNinetyEight.track8 g).elim
  · exact (hn fun g => ThreeNinetyEight.track9 g).elim
  · exact (hn fun g => ThreeNinetyEight.track10 g).elim
  · exact (hn fun g => ThreeNinetyEight.track11 g).elim
  · exact (hn fun g => ThreeNinetyEight.track12 g).elim
  · exact (hn fun g => ThreeNinetyEight.track13 g).elim
  · exact (hn fun g => ThreeNinetyEight.track14 g).elim
  · exact (hn fun g => ThreeNinetyEight.track15 g).elim
  · exact (hn fun g => ThreeNinetyEight.track16 g).elim
  · exact (hn fun g => ThreeNinetyEight.track17 g).elim
  · exact (hn fun g => ThreeNinetyEight.track17 g).elim
  · exact (hn fun g => ThreeNinetyEight.track19 g).elim
  · exact (hn fun g => ThreeNinetyEight.track20 g).elim
  · exact (hn fun g => ThreeNinetyEight.track21 g).elim
  · exact (hn fun g => ThreeNinetyEight.track21 g).elim
  · exact (hn fun g => ThreeNinetyEight.track23 g).elim
  · exact (hn fun g => ThreeNinetyEight.track24 g).elim
  · exact (hn fun g => ThreeNinetyEight.track25 g).elim
  · exact (hn fun g => ThreeNinetyEight.track26 g).elim
  · exact (hn fun g => ThreeNinetyEight.track27 g).elim
  · exact (hn fun g => ThreeNinetyEight.track28 g).elim
  · exact (hn fun g => ThreeNinetyEight.track29 g).elim
  · refine ⟨hP,hQ,?_⟩
    by_contra h'
    exact hn fun g => h' ⟨_,_,_,_,g⟩
  · exact (hn fun g => ThreeNinetyEight.track31 g).elim
  · exact (hn fun g => ThreeNinetyEight.track32 g).elim
  · exact (hn fun g => ThreeNinetyEight.track33 g).elim
  · exact (hn fun g => ThreeNinetyEight.track34 g).elim
  · exact (hn fun g => ThreeNinetyEight.track35 g).elim
  · exact (hn fun g => ThreeNinetyEight.track36 g).elim
  · exact (hn fun g => ThreeNinetyEight.track37 g).elim
  · exact (hn fun g => ThreeNinetyEight.track38 g).elim
  · exact (hn fun g => ThreeNinetyEight.track39 g).elim
  · exact (hn fun g => ThreeNinetyEight.track40 g).elim
  · exact (hn fun g => ThreeNinetyEight.track41 g).elim
  · exact (hn fun g => ThreeNinetyEight.ExtraEleven.routes g (by decide)).elim
  · exact (hn fun g => ThreeNinetyEight.ExtraEleven.routes g (by decide)).elim
  · exact (hn fun g => ThreeNinetyEight.track44_45 g).elim
  · exact (hn fun g => ThreeNinetyEight.track44_45 g).elim
  · exact (hn fun g => ThreeNinetyEight.track46 g).elim
  · exact (hn fun g => ThreeNinetyEight.track47 g).elim
  · exact (hn fun g => ThreeNinetyEight.track48 g).elim
  · exact (hn fun g => ThreeNinetyEight.track49 g).elim
  · exact (hn fun g => ThreeNinetyEight.track50 g).elim
  · exact (hn fun g => ThreeNinetyEight.track51 g).elim
  · exact (hn fun g => ThreeNinetyEight.track52 g).elim

end J2
