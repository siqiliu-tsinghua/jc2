module

public import J2.Eightfold.Screen
public import J2.TwoEighty.Cases

/-! # Remaining tracks for degrees 280 through 284 -/

@[expose] public section
namespace J2.Sieve

theorem to284 : afterNine 280 284 = [
    track 2 5 40 16 40 16 3 1 8 2 13 ⟨40,4,[]⟩ [40],
    track 2 5 40 16 40 16 8 3 8 5 5 ⟨40,8,[]⟩ [40],
    track 4 5 42 14 42 14 7 2 14 5 5 ⟨42,14,[]⟩ [42],
    track 2 5 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 4 5 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 4 5 44 12 44 12 4 1 4 3 5 ⟨44,4,[]⟩ [44],
    track 3 5 44 12 44 12 4 1 4 3 11 ⟨44,4,[]⟩ [44]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners284]
  decide +kernel

end J2.Sieve
