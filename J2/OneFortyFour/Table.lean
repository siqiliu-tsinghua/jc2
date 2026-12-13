module

public import J2.Path.Sieve

/-! # The four tracks through degree 146 -/

@[expose] public section
namespace J2.Sieve

theorem to146 : closedTracks 144 146 = [
    track 2 3 36 12 24 9 3 1 3 2 8 ⟨36,12,[(⟨36,12,4,1,12⟩,[3])]⟩ [36],
    track 3 4 28 8 28 8 4 1 4 3 3 ⟨28,4,[]⟩ [28],
    track 2 3 36 12 33 12 3 1 3 2 8 ⟨33,3,[]⟩ [33,3],
    track 2 3 36 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩ [36]] := by decide +kernel

end J2.Sieve
