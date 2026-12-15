module

public import J2.Eightfold.Screen
public import J2.TwoSeventyNine.Cases

/-! # Remaining tracks for degrees 279 through 279 -/

@[expose] public section
namespace J2.Sieve

theorem to279 : afterNine 279 279 = [
    track 2 3 69 24 69 24 3 1 3 2 8 ⟨69,3,[]⟩ [69]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners279]
  decide +kernel

end J2.Sieve
