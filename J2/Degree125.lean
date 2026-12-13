module

public import J2.Degree124
public import J2.OneTwentyFive.End

/-! # Double poles and the degree 125 theorem -/

@[expose] public section
namespace J2

theorem Sieve.to125 : Sieve.gridCases 125 125 = [⟨25,3,5,20,5,5,1,5,4,2⟩] := by decide +kernel

theorem MinBad.one_hundred_twenty_six_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 126 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,_,_⟩ :=
    h.grid_candidate h.one_hundred_twenty_five_le (show Q.totalDegree ≤ 125 by omega)
  rw [Sieve.to125,List.mem_singleton] at hw
  cases hw
  exact OneTwentyFive.exclude hb

theorem jc2_le_125 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 125 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 126 ≤ 125 by decide) (h.one_hundred_twenty_six_le.trans hd)

end J2
