module

public import J2.Eightfold.Screen
public import J2.TwoFiftySix.Cases

/-! # Remaining tracks for degrees 256 through 259 -/

@[expose] public section
namespace J2.Sieve

theorem to259 : afterNine 256 259 = [
    track 3 4 56 8 28 8 4 1 4 3 3 ⟨28,4,[]⟩ [28, 28],
    track 3 4 48 16 48 16 4 1 16 3 12 ⟨48,16,[]⟩ [48]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners259]
  decide +kernel

end J2.Sieve
