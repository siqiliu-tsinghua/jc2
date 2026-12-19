module

public import J2.Eightfold.Screen
public import J2.ThreeNinetyOne.Cases
import J2.Sieve.Endpoints

/-! # Remaining tracks for degrees 390 through 391 -/

@[expose] public section
namespace J2.Sieve

theorem to391 : afterNine 390 391 = [
    track 2 3 110 20 20 5 5 1 5 4 2 ⟨110,10,[(⟨110,20,6,1,10⟩,[5, 5, 5])]⟩ [110],
    track 2 3 110 20 20 5 5 1 5 4 2 ⟨110,10,[(⟨110,20,6,1,10⟩,[10, 5])]⟩ [110],
    track 2 3 110 20 20 5 5 1 5 4 2 ⟨110,10,[(⟨110,20,6,1,10⟩,[15])]⟩ [110],
    track 2 3 110 20 20 5 5 1 5 4 3 ⟨110,10,[(⟨110,20,6,1,10⟩,[5, 5, 5])]⟩ [110],
    track 2 3 110 20 20 5 5 1 5 4 3 ⟨110,10,[(⟨110,20,6,1,10⟩,[10, 5])]⟩ [110],
    track 2 3 110 20 20 5 5 1 5 4 3 ⟨110,10,[(⟨110,20,6,1,10⟩,[15])]⟩ [110],
    track 2 13 21 9 21 9 3 1 6 2 7 ⟨21,3,[]⟩ [21],
    track 3 5 60 18 33 12 3 1 3 2 7 ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩ [60],
    track 5 6 52 13 52 13 13 3 13 10 2 ⟨52,13,[]⟩ [52],
    track 4 5 66 12 66 12 6 1 6 5 4 ⟨66,6,[]⟩ [66],
    track 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩ [66],
    track 2 3 104 26 104 26 13 3 26 10 4 ⟨104,13,[]⟩ [104],
    track 2 3 104 26 104 26 13 3 26 10 5 ⟨104,13,[]⟩ [104],
    track 2 3 105 25 105 25 5 1 20 4 13 ⟨105,5,[]⟩ [105],
    track 2 3 117 13 117 13 13 1 52 12 5 ⟨117,13,[]⟩ [117]] := by
  unfold afterNine remaining
  rw [Endpoints.closedTracks_eq,corners391]
  decide +kernel

end J2.Sieve
