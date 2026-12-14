module

public import J2.Degree249
public import J2.TwoFifty.Table
public import J2.TwoFifty.First
public import J2.TwoFifty.Second
public import J2.TwoFifty.Third
public import J2.TwoFifty.Fourth
public import J2.TwoFifty.Fifth
public import J2.TwoFifty.Sixth

/-! # The Jacobian conjecture through degree 251 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_fifty_two_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 252 ≤ Q.totalDegree := by
  apply h.skip (lo := 250) (hi := 251) h.two_hundred_fifty_le
  apply afterNine_complete
  intro t ht
  rw [to251] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> intro P Q H z g
  · exact TwoFifty.first g.toBranch
  · exact TwoFifty.second g.toBranch
  · exact TwoFifty.third g.toBranch
  · exact TwoFifty.fourth g.toBranch
  · exact TwoFifty.fifth g.toBranch
  exact TwoFifty.sixth g.toBranch

theorem jc2_le_251 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 251 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 252 ≤ 251 by decide) (h.two_hundred_fifty_two_le.trans hd)

end J2
