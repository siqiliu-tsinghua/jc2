module

public import J2.Path.Survivor
public import J2.ThreeNinetyOne.Table
import J2.ThreeNinetyOne.Fives
import J2.ThreeNinetyOne.Parent
import J2.ThreeNinetyOne.RatioSixth
import J2.ThreeNinetyOne.Seven
import J2.ThreeNinetyOne.DoubleSites
import J2.ThreeNinetyOne.FourSites
import J2.ThreeNinetyOne.Four
import J2.ThreeNinetyOne.Quint
import J2.ThreeNinetyOne.Thirteen
import J2.ThreeNinetyOne.Single

/-! # The remaining degree pair and route in the range 390–391 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.only_390 (h : MinBad P Q) (hl : 390 ≤ Q.totalDegree)
    (hd : Q.totalDegree ≤ 391) :
    P.totalDegree = 312 ∧ Q.totalDegree = 390 ∧
      ∃ (U V H : Plane K) (z : K), Routed U V H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩ := by
  obtain ⟨t,ht,hn,hP,hQ⟩ := h.survivor hl hd
  rw [Sieve.to391] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl
  · exact (hn fun g => ThreeNinetyOne.track1 g).elim
  · exact (hn fun g => ThreeNinetyOne.track2 g).elim
  · exact (hn fun g => ThreeNinetyOne.track3 g).elim
  · exact (hn fun g => ThreeNinetyOne.track4 g).elim
  · exact (hn fun g => ThreeNinetyOne.track5 g).elim
  · exact (hn fun g => ThreeNinetyOne.track6 g).elim
  · exact (hn fun g => ThreeNinetyOne.track7 g).elim
  · exact (hn fun g => ThreeNinetyOne.track8 g).elim
  · exact (hn fun g => ThreeNinetyOne.track9 g).elim
  · exact (hn fun g => ThreeNinetyOne.track10 g).elim
  · refine ⟨hP,hQ,?_⟩
    by_contra h'
    exact hn fun g => h' ⟨_,_,_,_,g⟩
  · exact (hn fun g => ThreeNinetyOne.track12 g).elim
  · exact (hn fun g => ThreeNinetyOne.track13 g).elim
  · exact (hn fun g => ThreeNinetyOne.track14 g).elim
  · exact (hn fun g => ThreeNinetyOne.track15 g).elim

end J2
