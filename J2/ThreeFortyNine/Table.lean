module

public import J2.Eightfold.Screen
public import J2.ThreeFortyNine.Cases

/-! # Remaining tracks for degrees 345 through 349 -/

@[expose] public section
namespace J2.Sieve

set_option maxHeartbeats 2000000 in
theorem to349 : afterNine 345 349 = [
    track 3 5 51 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩ [51],
    track 4 5 51 18 51 18 3 1 3 2 14 ⟨51,3,[]⟩ [51],
    track 2 3 80 35 80 35 5 2 15 3 11 ⟨80,5,[]⟩ [80],
    track 2 3 92 23 92 23 5 1 23 4 15 ⟨92,23,[]⟩ [92],
    track 2 3 92 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩ [92],
    track 2 3 95 20 95 20 5 1 5 4 2 ⟨95,5,[]⟩ [95],
    track 2 3 95 20 95 20 5 1 5 4 3 ⟨95,5,[]⟩ [95]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners349]
  decide +kernel

end J2.Sieve
