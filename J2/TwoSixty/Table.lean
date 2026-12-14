module

public import J2.Eightfold.Screen
public import J2.TwoSixty.Cases

/-! # Remaining tracks for degrees 260 through 269 -/

@[expose] public section
namespace J2.Sieve

theorem to263 : afterNine 260 263 = [
    track 3 5 39 13 39 13 13 4 13 9 2 ⟨39,13,[]⟩ [39],
    track 3 4 52 13 52 13 13 3 13 10 4 ⟨52,13,[]⟩ [52]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners263]
  decide +kernel

theorem to269 : afterNine 264 269 = [
    track 3 4 55 11 55 11 11 2 11 9 5 ⟨55,11,[]⟩ [55],
    track 2 3 56 32 56 32 2 1 8 1 28 ⟨56,8,[]⟩ [56]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners269]
  decide +kernel

end J2.Sieve
