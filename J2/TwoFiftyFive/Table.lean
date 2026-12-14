module

public import J2.Eightfold.Screen
public import J2.TwoFiftyFive.Cases

/-! # Remaining tracks for degrees 255 -/

@[expose] public section
namespace J2.Sieve

theorem to255 : afterNine 255 255 = [
    track 2 3 60 25 60 25 5 2 5 3 9 ⟨60,5,[]⟩ [60],
    track 2 3 65 20 65 20 4 1 15 3 11 ⟨65,5,[]⟩ [65],
    track 2 3 68 17 68 17 17 4 17 13 2 ⟨68,17,[]⟩ [68],
    track 2 3 70 15 70 15 5 1 5 4 2 ⟨70,5,[]⟩ [70],
    track 2 3 70 15 70 15 5 1 5 4 3 ⟨70,5,[]⟩ [70]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners255]
  decide +kernel

end J2.Sieve
