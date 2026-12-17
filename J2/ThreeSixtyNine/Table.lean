module

public import J2.Eightfold.Screen
public import J2.ThreeSixtyNine.Cases

/-! # Remaining tracks for degrees 361 through 369 -/

@[expose] public section
namespace J2.Sieve

set_option maxHeartbeats 2000000 in
theorem to369 : afterNine 361 369 = [
    track 3 11 24 9 24 9 3 1 3 2 4 ⟨24,3,[]⟩ [24],
    track 7 11 24 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩ [24],
    track 5 7 39 13 39 13 13 4 13 9 3 ⟨39,13,[]⟩ [39],
    track 3 4 63 28 63 28 7 3 7 4 3 ⟨63,7,[]⟩ [63],
    track 3 4 63 28 63 28 7 3 7 4 4 ⟨63,7,[]⟩ [63],
    track 3 4 78 13 78 13 13 2 13 11 3 ⟨78,13,[]⟩ [78],
    track 2 3 88 33 88 33 11 4 11 7 2 ⟨88,11,[]⟩ [88],
    track 2 3 88 33 88 33 11 4 11 7 5 ⟨88,11,[]⟩ [88],
    track 2 3 110 11 110 11 11 1 11 10 2 ⟨110,11,[]⟩ [110]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners369]
  decide +kernel

end J2.Sieve
