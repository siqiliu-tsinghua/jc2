module

public import J2.Eightfold.Screen
public import J2.TwoSeventy.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 270 through 272 -/

@[expose] public section
namespace J2.Sieve

theorem to272 : afterNine 270 272 = [
    track 3 5 42 12 24 9 3 1 3 2 7 ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩ [42],
    track 2 3 72 18 33 12 3 1 3 2 8 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩ [60, 6, 6],
    track 2 3 75 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42, 9, 9, 9, 6],
    track 2 3 72 18 42 15 3 1 3 2 8 ⟨54,6,[(⟨54,18,4,1,6⟩,[3])]⟩ [54, 6, 6, 6],
    track 2 3 75 15 45 10 5 1 5 4 2 ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩ [75],
    track 2 3 75 15 45 10 5 1 5 4 3 ⟨75,15,[(⟨75,15,6,1,15⟩,[5])]⟩ [75],
    track 2 3 63 27 63 27 3 1 18 2 21 ⟨63,9,[]⟩ [63],
    track 2 3 66 24 66 24 3 1 6 2 17 ⟨66,3,[]⟩ [66],
    track 2 3 75 15 70 15 5 1 5 4 2 ⟨70,5,[]⟩ [70, 5],
    track 2 3 75 15 70 15 5 1 5 4 3 ⟨70,5,[]⟩ [70, 5],
    track 2 3 72 18 72 18 9 2 18 7 6 ⟨72,18,[]⟩ [72]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners272]
  decide +kernel

end J2.Sieve
