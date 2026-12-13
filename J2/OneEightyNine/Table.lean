module

public import J2.Path.Sieve

/-! # The two heavy horizontal places through degree 191 -/

@[expose] public section
namespace J2.Sieve

theorem to191 : closedTracks 189 191 =
    [track 2 3 54 9 24 9 3 1 3 2 8 ⟨24,3,[]⟩ [24,24,3,3]] :=
  by decide +kernel

end J2.Sieve
