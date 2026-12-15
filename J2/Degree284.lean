module

public import J2.Degree279
public import J2.TwoEighty.Table
public import J2.TwoEighty.First
public import J2.ThreeFives.Binomial
public import J2.TwoEighty.Third
public import J2.TwoEighty.Fourth
public import J2.TwoEighty.Fifth
public import J2.TwoEighty.Sixth
public import J2.TwoEighty.Seventh

/-! # The Jacobian conjecture through degree 284 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_eighty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 285 ≤ Q.totalDegree := by
  apply h.skip (lo := 280) (hi := 284) h.two_hundred_eighty_le
  apply afterNine_complete
  intro t ht
  rw [to284] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoEighty.first g.toBranch
  · exact ThreeFives.Quintic.exclude g.toBranch
  · exact TwoEighty.third g.toBranch
  · exact TwoEighty.fourth g.toBranch
  · exact TwoEighty.fifth g.toBranch
  · exact TwoEighty.sixth g.toBranch
  exact TwoEighty.seventh g.toBranch

theorem jc2_le_284 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 284 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 285 ≤ 284 by decide) (h.two_hundred_eighty_five_le.trans hd)

end J2
