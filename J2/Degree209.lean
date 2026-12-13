module

public import J2.Degree206
public import J2.Eightfold.Full

/-! # The Jacobian conjecture through degree 209 -/

@[expose] public section
namespace J2
open Sieve

theorem Sieve.to209 : remaining 207 209 = [
    track 2 3 51 18 51 18 3 1 3 2 8 ⟨51,3,[]⟩ [51]] := by decide +kernel

theorem MinBad.two_hundred_ten_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 210 ≤ Q.totalDegree := by
  apply h.skip (lo := 207) (hi := 209) h.two_hundred_seven_le
  apply remaining_complete
  intro t ht
  rw [to209,List.mem_singleton] at ht
  subst t
  intro P Q H z g
  exact Eightfold.exclude207 g.toBranch

theorem jc2_le_209 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 209 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 210 ≤ 209 by decide) (h.two_hundred_ten_le.trans hd)

end J2
