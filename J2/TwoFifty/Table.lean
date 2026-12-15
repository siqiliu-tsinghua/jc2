module

public import J2.Eightfold.Screen
public import J2.TwoFifty.Cases

/-! # Six tracks at degree 250 -/

@[expose] public section
namespace J2.Sieve

theorem to251 : afterNine 250 251 = [
    track 2 5 35 15 35 15 5 2 5 3 3 ⟨35,5,[]⟩ [35],
    track 4 5 35 15 35 15 5 2 5 3 4 ⟨35,5,[]⟩ [35],
    track 2 5 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40],
    track 4 5 40 10 40 10 5 1 10 4 6 ⟨40,5,[]⟩ [40],
    track 2 5 40 10 40 10 5 1 10 4 8 ⟨40,5,[]⟩ [40],
    track 4 5 40 10 40 10 5 1 10 4 8 ⟨40,5,[]⟩ [40]] := by
  unfold afterNine remaining closedTracks tracks
  rw [corners251]
  decide +kernel

end J2.Sieve
