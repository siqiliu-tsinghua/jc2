module

public import J2.Degree300
public import J2.ThreeEleven.Table
public import J2.WideTriple.SixEnd
public import J2.QuarticEleven.End
public import J2.ThreeEleven.Eight
public import J2.ThreeEleven.Seven
public import J2.IntegralThree.End
public import J2.TripleSixteen.End
public import J2.TallSeventeen.End
public import J2.ThreeEleven.Five
public import J2.ThreeEleven.Ninth

/-! # The Jacobian conjecture through degree 311 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.three_hundred_twelve_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 312 ≤ Q.totalDegree := by
  apply h.skip (lo := 301) (hi := 311) h.three_hundred_one_le
  apply afterNine_complete
  intro t ht
  rw [to311] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact WideTriple.Six.exclude g.toBranch
  · exact QuarticEleven.exclude g.toBranch
  · exact ThreeEleven.third g
  · exact ThreeEleven.Seven.exclude g.toBranch
  · exact IntegralThree.exclude g.toBranch
  · exact TripleSixteen.exclude g.toBranch
  · exact TallSeventeen.exclude g.toBranch
  · exact ThreeEleven.Five.exclude g.toBranch
  exact ThreeEleven.ninth g.toBranch

theorem jc2_le_311 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 311 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 312 ≤ 311 by decide) (h.three_hundred_twelve_le.trans hd)

end J2
