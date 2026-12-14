module

public import J2.Eightfold.Screen
public import J2.TwoSeventyThree.Cases

/-! # Remaining tracks for degrees 273 through 278 -/

@[expose] public section
namespace J2.Sieve

theorem to278 : afterNine 273 278 = [
    track 8 11 20 5 20 5 5 1 5 4 3 ⟨20,5,[]⟩ [20],
    track 3 5 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45],
    track 2 5 45 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩ [45],
    track 3 4 51 18 51 18 3 1 3 2 11 ⟨51,3,[]⟩ [51],
    track 2 3 65 26 65 26 13 5 13 8 2 ⟨65,13,[]⟩ [65],
    track 2 3 65 26 65 26 13 5 13 8 4 ⟨65,13,[]⟩ [65],
    track 2 3 70 21 70 21 7 2 7 5 2 ⟨70,7,[]⟩ [70],
    track 2 3 78 13 78 13 13 2 13 11 2 ⟨78,13,[]⟩ [78]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners278]
  decide +kernel

end J2.Sieve
