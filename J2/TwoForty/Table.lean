module

public import J2.Eightfold.Screen
public import J2.TwoForty.Cases

/-! # Sixteen tracks in three degree pairs through degree 242 -/

@[expose] public section
namespace J2.Sieve

theorem to242 : remaining 240 242 = [
    track 3 4 48 12 12 4 4 1 4 3 3 ⟨48,12,[(⟨48,12,9,2,12⟩,[4])]⟩ [48],
    track 2 3 70 10 20 5 5 1 5 4 2 ⟨70,10,[(⟨70,10,10,1,10⟩,[5])]⟩ [70],
    track 2 3 70 10 20 5 5 1 5 4 3 ⟨70,10,[(⟨70,10,10,1,10⟩,[5])]⟩ [70],
    track 3 5 36 12 24 9 3 1 3 2 7 ⟨36,12,[(⟨36,12,4,1,12⟩,[3])]⟩ [36],
    track 2 3 64 16 28 8 4 1 4 3 7 ⟨64,16,[(⟨64,16,9,2,16⟩,[4])]⟩ [64],
    track 3 5 36 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ [30, 3, 3],
    track 3 5 36 12 33 12 3 1 3 2 7 ⟨33,3,[]⟩ [33, 3],
    track 3 4 45 15 33 12 3 1 3 2 11 ⟨45,15,[(⟨45,15,4,1,15⟩,[3])]⟩ [45],
    track 3 4 45 15 35 15 5 2 5 3 7 ⟨35,5,[]⟩ [35, 5, 5],
    track 2 3 64 16 36 12 4 1 12 3 9 ⟨64,8,[(⟨64,16,7,1,8⟩,[4])]⟩ [64],
    track 3 5 36 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩ [36],
    track 3 4 45 15 42 15 3 1 3 2 11 ⟨42,3,[]⟩ [42, 3],
    track 3 4 48 12 44 12 4 1 4 3 3 ⟨44,4,[]⟩ [44, 4],
    track 2 3 55 25 55 25 5 2 15 3 11 ⟨55,5,[]⟩ [55],
    track 2 3 64 16 60 16 4 1 4 3 7 ⟨60,4,[]⟩ [60, 4],
    track 2 3 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩ [60]] := by
  unfold remaining closedTracks tracks
  rw [corners242]
  decide +kernel

end J2.Sieve
