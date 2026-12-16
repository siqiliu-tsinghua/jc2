module

public import J2.Eightfold.Screen
public import J2.ThreeTwentyThree.Cases

/-! # Remaining tracks for degrees 320 through 323 -/

@[expose] public section
namespace J2.Sieve

theorem to323 : afterNine 320 323 = [
    track 3 4 64 16 12 4 4 1 4 3 3 ⟨64,8,[(⟨64,16,13,3,8⟩,[4])]⟩ [64],
    track 7 10 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩ [24],
    track 3 4 64 16 28 8 4 1 4 3 3 ⟨64,16,[(⟨64,16,9,2,16⟩,[4])]⟩ [64],
    track 4 5 56 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩ [28, 28],
    track 7 8 30 10 30 10 10 3 10 7 3 ⟨30,10,[]⟩ [30],
    track 3 4 60 20 35 15 5 2 5 3 7 ⟨60,10,[(⟨60,20,5,1,10⟩,[5])]⟩ [60],
    track 2 5 48 16 40 16 3 1 8 2 13 ⟨40,4,[]⟩ [40, 4, 4],
    track 3 5 48 16 48 16 4 1 16 3 10 ⟨48,16,[]⟩ [48],
    track 2 5 48 16 48 16 4 1 16 3 12 ⟨48,16,[]⟩ [48],
    track 3 5 48 16 48 16 16 5 16 11 2 ⟨48,16,[]⟩ [48],
    track 3 5 56 8 56 8 8 1 8 7 2 ⟨56,8,[]⟩ [56],
    track 4 5 56 8 56 8 8 1 8 7 3 ⟨56,8,[]⟩ [56],
    track 3 4 64 16 60 16 4 1 4 3 3 ⟨60,4,[]⟩ [60, 4],
    track 3 4 60 20 60 20 5 1 40 4 12 ⟨60,10,[]⟩ [60]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners323]
  decide +kernel

end J2.Sieve
