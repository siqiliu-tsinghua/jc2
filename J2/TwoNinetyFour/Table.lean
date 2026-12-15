module

public import J2.Eightfold.Screen
public import J2.TwoNinetyFour.Cases

/-! # Remaining tracks for degree 294 -/

@[expose] public section
namespace J2.Sieve

theorem to294 : afterNine 294 294 = [
    track 2 7 35 7 35 7 7 1 14 6 4 ⟨35,7,[]⟩ [35],
    track 2 3 84 14 84 14 7 1 14 6 5 ⟨84,7,[]⟩ [84]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners294]
  decide +kernel

end J2.Sieve
