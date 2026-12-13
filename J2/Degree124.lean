module

public import J2.Degree119
public import J2.Lower.Slope
public import J2.OneTwenty.Corner

/-! # Exclusion of the three crossings in degree 120 -/

@[expose] public section
namespace J2

theorem Sieve.to124 : Sieve.gridCases 120 124 =
    [⟨40,2,3,28,8,4,1,4,3,4⟩,⟨40,2,3,28,8,4,1,4,3,7⟩,
     ⟨40,2,3,30,10,4,1,10,3,6⟩] := by decide +kernel

theorem MinBad.one_hundred_twenty_five_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 125 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,_,_,_,_,w,he⟩ :=
    h.grid_normal h.one_hundred_twenty_le (show Q.totalDegree ≤ 124 by omega)
  rw [Sieve.to124] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with e|e|e <;> cases e
  · exact OneTwenty.four hb w he
  · exact OneTwenty.seven hb w he
  · exact OneTwenty.six hb

theorem jc2_le_124 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 124 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 125 ≤ 124 by decide) (h.one_hundred_twenty_five_le.trans hd)

end J2
