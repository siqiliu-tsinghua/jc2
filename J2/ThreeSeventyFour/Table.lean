module

public import J2.Eightfold.Screen
public import J2.ThreeSeventyFour.Cases

/-! # Remaining tracks for degrees 370 through 374 -/

@[expose] public section
namespace J2.Sieve

set_option maxHeartbeats 2000000 in
theorem to374 : afterNine 370 374 = [
    track 3 4 69 24 69 24 3 1 3 2 11 ⟨69,3,[]⟩ [69]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners374]
  decide +kernel

end J2.Sieve
