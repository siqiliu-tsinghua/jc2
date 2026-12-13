module

public import J2.Degree127
public import J2.OneTwentyEight.End

/-! # Conjugate triple roots and the degree 131 theorem -/

@[expose] public section
namespace J2

theorem Sieve.to131 : Sieve.gridCases 128 131 = [⟨32,3,4,24,8,4,1,8,3,6⟩] := by decide +kernel

theorem MinBad.one_hundred_thirty_two_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 132 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,_,_⟩ :=
    h.grid_candidate h.one_hundred_twenty_eight_le (show Q.totalDegree ≤ 131 by omega)
  rw [Sieve.to131,List.mem_singleton] at hw
  cases hw
  exact OneTwentyEight.exclude hb

theorem jc2_le_131 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 131 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 132 ≤ 131 by decide) (h.one_hundred_thirty_two_le.trans hd)

end J2
