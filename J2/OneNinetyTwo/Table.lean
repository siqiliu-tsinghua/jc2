module

public import J2.Path.Sieve

/-! # All six tracks from 192 to 195 -/

@[expose] public section
namespace J2.Sieve

theorem to195 : closedTracks 192 195 = [
    track 3 4 40 8 12 4 4 1 4 3 3 ⟨40,8,[(⟨40,8,7,1,8⟩,[4])]⟩ [40],
    track 2 3 56 8 28 8 4 1 4 3 7 ⟨28,4,[]⟩ [28,28],
    track 3 4 36 12 33 12 3 1 3 2 11 ⟨33,3,[]⟩ [33,3],
    track 2 3 48 16 48 16 4 1 16 3 12 ⟨48,16,[]⟩ [48],
    track 2 3 48 16 48 16 16 5 16 11 2 ⟨48,16,[]⟩ [48],
    track 2 3 56 8 56 8 8 1 8 7 2 ⟨56,8,[]⟩ [56]] := by decide +kernel

end J2.Sieve
