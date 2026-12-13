module

public import J2.Degree100

/-! # The two inherited congruences close degrees 101 through 107 -/

@[expose] public section
namespace J2

theorem Sieve.to119 : Sieve.gridCases 101 119 =
    [⟨16,5,7,12,4,4,1,4,3,3⟩,
     ⟨36,2,3,24,9,3,1,3,2,6⟩,⟨36,2,3,24,9,3,1,3,2,8⟩,
     ⟨36,2,3,28,8,4,1,4,3,4⟩,⟨36,2,3,28,8,4,1,4,3,7⟩,
     ⟨36,2,3,30,6,6,1,6,5,3⟩] := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.degree108_or_112 (h : MinBad P Q) (hd : Q.totalDegree ≤ 119) :
    (P.totalDegree = 72 ∧ Q.totalDegree = 108) ∨
      (P.totalDegree = 80 ∧ Q.totalDegree = 112) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb,hw,hf,hg⟩ :=
    h.grid_candidate h.one_hundred_one_le hd
  rw [Sieve.to119] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [← hf,← hg,hb.degrees.left,hb.degrees.right]
  rcases hw with he|he|he|he|he|he <;> cases he <;> decide

theorem MinBad.one_hundred_eight_le (h : MinBad P Q) : 108 ≤ Q.totalDegree := by
  by_contra! hn
  have := h.degree108_or_112 (by omega)
  omega

theorem jc2_le_107 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 107 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 108 ≤ 107 by decide) (h.one_hundred_eight_le.trans hd)

end J2
