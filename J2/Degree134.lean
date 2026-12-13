module

public import J2.Degree131
public import J2.OneThirtyTwo.Six
public import J2.TwoRoots.End

/-! # Two orbits, the two-root sum and the degree 134 theorem -/

@[expose] public section
namespace J2

theorem Sieve.to134 : Sieve.gridCases 132 134 =
    [⟨33,3,4,24,9,3,1,3,2,6⟩,⟨44,2,3,33,11,4,1,11,3,8⟩] := by decide +kernel

theorem MinBad.one_hundred_thirty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 135 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,_,_⟩ :=
    h.grid_candidate h.one_hundred_thirty_two_le (show Q.totalDegree ≤ 134 by omega)
  rw [Sieve.to134,List.mem_cons,List.mem_singleton] at hw
  rcases hw with hw|hw <;> cases hw
  · exact OneThirtyTwo.exclude_six hb
  · exact TwoRoots.exclude_132 hb

theorem jc2_le_134 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 134 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 135 ≤ 134 by decide) (h.one_hundred_thirty_five_le.trans hd)

end J2
