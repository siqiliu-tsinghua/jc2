module

public import J2.Degree251
public import J2.TwoFiftyTwo.Table
public import J2.TwoFiftyTwo.Levels.End
public import J2.TwoFiftyTwo.Spectrum.End
public import J2.TwoFiftyTwo.SevenPair.Close
public import J2.TwoFiftyTwo.Fifth
public import J2.TwoFiftyTwo.Single
public import J2.TwoFiftyTwo.Links
public import J2.TwoFiftyTwo.Eighth
public import J2.TwoFiftyTwo.Ninth
public import J2.TwoFiftyTwo.Tenth
public import J2.TwoFiftyTwo.Seventeen.Close
public import J2.TwoFiftyTwo.Twenty.End
public import J2.TwoFiftyTwo.DoubleCover.Six
public import J2.TwoFiftyTwo.DoubleCover.Nine
public import J2.TwoFiftyTwo.LevelTwo.Six
public import J2.TwoFiftyTwo.LevelTwo.Eight
public import J2.TwoFiftyTwo.LevelTwo.Ten

/-! # The Jacobian conjecture through degree 254 -/

@[expose] public section
namespace J2
open Sieve

theorem MinBad.two_hundred_fifty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 255 ≤ Q.totalDegree := by
  apply h.skip (lo := 252) (hi := 254) h.two_hundred_fifty_two_le
  apply remaining_complete
  intro t ht
  rw [to254] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro P Q H z g
  · exact TwoFiftyTwo.first g
  · exact TwoFiftyTwo.second g
  · exact TwoFiftyTwo.Spectrum.third g
  · exact TwoFiftyTwo.fourth g
  · exact TwoFiftyTwo.fifth g
  · exact TwoFiftyTwo.sixth g
  · exact TwoFiftyTwo.seventh g
  · exact TwoFiftyTwo.eighth g
  · exact TwoFiftyTwo.ninth g
  · exact TwoFiftyTwo.tenth g
  · exact TwoFiftyTwo.eleventh g
  · exact TwoFiftyTwo.twelfth g
  · exact TwoFiftyTwo.seventeen g
  · exact TwoFiftyTwo.seventeen g
  · exact TwoFiftyTwo.fifteenth g
  · exact TwoFiftyTwo.Twenty.sixteenth g.toBranch
  · exact TwoFiftyTwo.DoubleCover.seventeenth g
  · exact TwoFiftyTwo.DoubleCover.eighteenth g
  · exact TwoFiftyTwo.LevelTwo.nineteenth g
  · exact TwoFiftyTwo.LevelTwo.twentieth g
  exact TwoFiftyTwo.LevelTwo.last g

theorem jc2_le_254 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 254 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 255 ≤ 254 by decide) (h.two_hundred_fifty_five_le.trans hd)

end J2
