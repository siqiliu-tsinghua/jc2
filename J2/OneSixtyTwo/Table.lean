module

public import J2.Path.Sieve

/-! # Two remaining tracks through degree 164 -/

@[expose] public section
namespace J2.Sieve

theorem to164 : closedTracks 160 164 = [
    track 7 10 12 4 12 4 4 1 4 3 3 ⟨12,4,[]⟩ [12],
    track 2 3 42 12 24 9 3 1 3 2 8 ⟨42,6,[(⟨42,12,6,1,6⟩,[3])]⟩ [42]] :=
  by decide +kernel

end J2.Sieve
