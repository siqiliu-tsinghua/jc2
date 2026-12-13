module

public import J2.Path.Sieve

/-! # The eleven tracks in degrees 180 through 188 -/

@[expose] public section
namespace J2.Sieve

theorem to188 : closedTracks 180 188 = [
    track 2 3 50 10 20 5 5 1 5 4 2 ⟨50,10,[(⟨50,10,6,1,10⟩,[5])]⟩ [50],
    track 2 3 50 10 20 5 5 1 5 4 3 ⟨50,10,[(⟨50,10,6,1,10⟩,[5])]⟩ [50],
    track 3 5 27 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩ [24,3],
    track 4 5 28 8 28 8 4 1 4 3 5 ⟨28,4,[]⟩ [28],
    track 4 5 30 6 30 6 6 1 6 5 4 ⟨30,6,[]⟩ [30],
    track 2 3 45 15 33 12 3 1 3 2 8 ⟨45,15,[(⟨45,15,4,1,15⟩,[3])]⟩ [45],
    track 3 4 33 12 33 12 3 1 3 2 11 ⟨33,3,[]⟩ [33],
    track 2 3 48 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩ [36,4,4,4],
    track 2 3 45 15 42 15 3 1 3 2 8 ⟨42,3,[]⟩ [42,3],
    track 2 3 48 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩ [44,4],
    track 2 3 45 15 45 15 4 1 15 3 11 ⟨45,5,[]⟩ [45]] :=
  by decide +kernel

end J2.Sieve
