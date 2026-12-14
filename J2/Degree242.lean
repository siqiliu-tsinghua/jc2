module

public import J2.Degree239
public import J2.TwoForty.Reduction
public import J2.TwoForty.Sixteenth

/-! # The Jacobian conjecture through degree 242 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_forty_three_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 243 ≤ Q.totalDegree := by
  apply h.skip (lo := 240) (hi := 242) h.two_hundred_forty_le
  apply remaining_complete
  intro t ht
  by_cases he : t = track 2 3 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩ [60]
  · subst t
    intro g
    exact TwoForty.sixteenth g.toBranch
  exact TwoForty.reduce t ht he

theorem jc2_le_242 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 242 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 243 ≤ 242 by decide) (h.two_hundred_forty_three_le.trans hd)

end J2
