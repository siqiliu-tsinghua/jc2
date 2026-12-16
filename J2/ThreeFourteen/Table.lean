module

public import J2.Eightfold.Screen
public import J2.ThreeFourteen.Cases

/-! # Remaining tracks for degrees 312 through 314 -/

@[expose] public section
namespace J2.Sieve

theorem to314 : afterNine 312 314 = [
    track 3 4 60 18 33 12 3 1 3 2 11 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩ [60],
    track 2 3 76 28 76 28 3 1 8 2 23 ⟨76,4,[]⟩ [76],
    track 2 3 78 26 78 26 13 4 26 9 6 ⟨78,26,[]⟩ [78]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners314]
  decide +kernel

end J2.Sieve
