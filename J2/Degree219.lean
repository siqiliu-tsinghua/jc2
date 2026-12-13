module

public import J2.Degree215
public import J2.TwoSixteen.First
public import J2.TwoSixteen.Eighteen
public import J2.TwoSixteen.Fourth
public import J2.TwoSixteen.Sixth
public import J2.TwoSixteen.Seventh

/-! # The Jacobian conjecture through degree 219 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_twenty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 220 ≤ Q.totalDegree := by
  apply h.skip (lo := 216) (hi := 219) h.two_hundred_sixteen_le
  intro t ht
  rw [to219] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoSixteen.first g.centered.toNormal
  · exact TwoSixteen.second g
  · exact TwoSixteen.third_track g
  · exact TwoSixteen.fourth g.toBranch g.centered
  · exact TwoSixteen.fifth g
  · exact TwoSixteen.sixth g.toBranch
  · exact TwoSixteen.seventh g.toBranch

theorem jc2_le_219 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 219 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 220 ≤ 219 by decide) (h.two_hundred_twenty_le.trans hd)

end J2
