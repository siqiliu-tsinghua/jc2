module

public import J2.Eightfold.Screen
public import J2.TwoEightyFive.Cases

/-! # Remaining tracks for degrees 285 through 287 -/

@[expose] public section
namespace J2.Sieve

theorem to287 : afterNine 285 287 = [
    track 3 5 42 15 42 15 3 1 3 2 7 ⟨42,3,[]⟩ [42],
    track 4 5 42 15 42 15 3 1 3 2 14 ⟨42,3,[]⟩ [42],
    track 2 3 76 19 76 19 5 1 19 4 8 ⟨76,19,[]⟩ [76]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners287]
  decide +kernel

end J2.Sieve
