module

public import J2.Degree125
public import J2.OneTwentySix.End

/-! # Exclusion of the fivefold chart and the degree 127 theorem -/

@[expose] public section
namespace J2

theorem Sieve.to127 : Sieve.gridCases 126 127 = [⟨42,2,3,35,7,7,1,14,6,5⟩] := by decide +kernel

theorem MinBad.one_hundred_twenty_eight_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 128 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,_,_⟩ :=
    h.grid_candidate h.one_hundred_twenty_six_le (show Q.totalDegree ≤ 127 by omega)
  rw [Sieve.to127,List.mem_singleton] at hw
  cases hw
  exact OneTwentySix.exclude hb

theorem jc2_le_127 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 127 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 128 ≤ 127 by decide) (h.one_hundred_twenty_eight_le.trans hd)

end J2
