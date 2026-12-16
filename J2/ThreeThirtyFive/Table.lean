module

public import J2.Eightfold.Screen
public import J2.ThreeThirtyFive.Cases

/-! # Remaining tracks for degrees 330 through 335 -/

@[expose] public section
namespace J2.Sieve

theorem to335 : afterNine 330 335 = [
    track 3 5 48 18 48 18 3 1 6 2 10 ⟨48,3,[]⟩ [48],
    track 2 5 48 18 48 18 3 1 6 2 14 ⟨48,3,[]⟩ [48],
    track 2 5 55 11 55 11 11 2 11 9 3 ⟨55,11,[]⟩ [55],
    track 2 5 55 11 55 11 11 2 11 9 5 ⟨55,11,[]⟩ [55],
    track 2 3 85 25 85 25 4 1 15 3 11 ⟨85,5,[]⟩ [85],
    track 2 3 90 20 90 20 5 1 10 4 6 ⟨90,5,[]⟩ [90],
    track 2 3 90 20 90 20 5 1 10 4 14 ⟨90,5,[]⟩ [90]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners335]
  decide +kernel

end J2.Sieve
