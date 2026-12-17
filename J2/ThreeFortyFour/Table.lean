module

public import J2.Eightfold.Screen
public import J2.ThreeFortyFour.Cases

/-! # Remaining tracks for degrees 340 through 344 -/

@[expose] public section
namespace J2.Sieve

set_option maxHeartbeats 2000000 in
theorem to344 : afterNine 340 344 = [
    track 6 7 42 7 42 7 7 1 7 6 4 ⟨42,7,[]⟩ [42],
    track 3 4 60 25 60 25 5 2 5 3 7 ⟨60,5,[]⟩ [60],
    track 3 4 70 15 70 15 5 1 5 4 9 ⟨70,5,[]⟩ [70],
    track 2 3 84 30 84 30 3 1 6 2 17 ⟨84,3,[]⟩ [84],
    track 2 3 84 30 84 30 3 1 6 2 24 ⟨84,3,[]⟩ [84],
    track 2 3 84 30 84 30 3 1 6 2 26 ⟨84,3,[]⟩ [84]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners344]
  decide +kernel

end J2.Sieve
