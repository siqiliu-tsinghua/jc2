module

public import J2.HundredEight.Remaining
public import J2.Seven.End

/-! # The sevenfold root closes the last degree 108 branch -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.only112 (h : MinBad P Q) (hd : Q.totalDegree ≤ 119) :
    P.totalDegree = 80 ∧ Q.totalDegree = 112 ∧
      ∃ F G H : Plane K, ∃ z, Branch F G H z 16 5 7 12 4 4 1 4 3 3 := by
  rcases h.up_to119 hd with hh|⟨_,_,_,_,_,_,hb⟩
  · exact hh
  · exact (Seven.exclude28_seven hb).elim

theorem MinBad.one_hundred_twelve_le (h : MinBad P Q) : 112 ≤ Q.totalDegree := by
  by_contra! hn
  have := (h.only112 (by omega)).2.1
  omega

theorem jc2_le_111 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 111 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 112 ≤ 111 by decide) (h.one_hundred_twelve_le.trans hd)

end J2
