module

public import J2.Eightfold.Screen
public import J2.ThreeFiftyNine.Cases

/-! # Remaining tracks for degrees 350 through 359 -/

@[expose] public section
namespace J2.Sieve

set_option maxHeartbeats 2000000 in
theorem to359 : afterNine 350 359 = [
    track 15 22 12 4 12 4 4 1 4 3 3 ⟨12,4,[]⟩ [12],
    track 7 17 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩ [15],
    track 3 11 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 2 3 90 27 33 12 3 1 3 2 8 ⟨90,9,[(⟨90,27,19,5,9⟩,[3])]⟩ [90],
    track 2 7 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40],
    track 3 7 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40],
    track 5 7 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40],
    track 4 5 55 15 55 15 5 1 20 4 9 ⟨55,5,[]⟩ [55],
    track 3 4 56 32 56 32 2 1 8 1 28 ⟨56,8,[]⟩ [56],
    track 2 3 87 30 87 30 3 1 3 2 8 ⟨87,3,[]⟩ [87]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners359]
  decide +kernel

end J2.Sieve
