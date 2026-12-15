module

public import J2.Eightfold.Screen
public import J2.TwoFortyThree.Cases

/-! # The two remaining eightfold tracks through degree 244 -/

@[expose] public section
namespace J2.Sieve

theorem to244 : afterNine 243 244 = [
    track 2 3 63 18 24 9 3 1 3 2 8 ⟨63,9,[(⟨63,18,13,3,9⟩,[3])]⟩ [63],
    track 2 3 60 21 60 21 3 1 3 2 8 ⟨60,3,[]⟩ [60]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners244]
  decide +kernel

end J2.Sieve
