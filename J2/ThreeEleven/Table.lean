module

public import J2.Eightfold.Screen
public import J2.ThreeEleven.Cases

/-! # Remaining tracks for degrees 301 through 311 -/

@[expose] public section
namespace J2.Sieve

theorem to311 : afterNine 301 311 = [
    track 13 19 12 4 12 4 4 1 4 3 3 ⟨12,4,[]⟩ [12],
    track 4 11 21 7 21 7 7 2 7 5 3 ⟨21,7,[]⟩ [21],
    track 2 3 78 24 42 15 3 1 3 2 8 ⟨78,6,[(⟨78,24,4,1,6⟩,[3, 3, 3])]⟩ [78],
    track 3 4 57 19 57 19 7 2 19 5 7 ⟨57,19,[]⟩ [57],
    track 3 4 57 19 57 19 19 6 19 13 3 ⟨57,19,[]⟩ [57],
    track 3 4 60 16 60 16 4 1 4 3 3 ⟨60,4,[]⟩ [60],
    track 2 3 75 27 75 27 3 1 6 2 17 ⟨75,3,[]⟩ [75],
    track 2 3 85 17 85 17 6 1 17 5 5 ⟨85,17,[]⟩ [85],
    track 2 3 85 17 85 17 17 3 34 14 5 ⟨85,17,[]⟩ [85]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners311]
  decide +kernel

end J2.Sieve
