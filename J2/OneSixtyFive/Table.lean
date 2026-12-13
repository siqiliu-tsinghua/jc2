module

public import J2.Path.Sieve

/-! # The tracks in degrees 165 through 167 -/

@[expose] public section
namespace J2.Sieve

theorem to167 : closedTracks 165 167 = [
    track 3 5 24 9 24 9 3 1 3 2 7 ⟨24,3,[]⟩ [24],
    track 2 3 45 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45],
    track 2 3 45 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩ [45]] :=
  by decide +kernel

end J2.Sieve
