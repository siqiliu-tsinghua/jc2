module

public import J2.Path.Sieve

/-! # The four tracks in degrees 168 through 170 -/

@[expose] public section
namespace J2.Sieve

theorem to170 : closedTracks 168 170 = [
    track 2 3 35 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩ [35],
    track 2 3 40 16 40 16 8 3 8 5 3 ⟨40,8,[]⟩ [40],
    track 2 3 42 14 42 14 7 2 14 5 6 ⟨42,14,[]⟩ [42],
    track 2 3 44 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩ [44]] :=
  by decide +kernel

end J2.Sieve
