module

public import J2.Degree87
public import J2.Sieve.Grid

/-! # Through degree 100 only (66,99) with a (24,9) crossing can survive -/

@[expose] public section
namespace J2

theorem Sieve.to100 : Sieve.gridCases 88 100 =
    [⟨33,2,3,24,9,3,1,3,2,6⟩,⟨33,2,3,24,9,3,1,3,2,8⟩] := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.degree99 (h : MinBad P Q) (hd : Q.totalDegree ≤ 100) :
    P.totalDegree = 66 ∧ Q.totalDegree = 99 ∧
      ∃ F G H : Plane K, ∃ (z : K) (k : ℕ), (k = 6 ∨ k = 8) ∧
        Branch F G H z 33 2 3 24 9 3 1 3 2 k := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hw,hf,hg⟩ := h.grid_candidate h.eighty_eight_le hd
  rw [Sieve.to100,List.mem_cons,List.mem_singleton] at hw
  rcases hw with he|he <;> cases he
  · exact ⟨hf.symm.trans hb.degrees.left,hg.symm.trans hb.degrees.right,F,G,H,z,6,.inl rfl,hb⟩
  · exact ⟨hf.symm.trans hb.degrees.left,hg.symm.trans hb.degrees.right,F,G,H,z,8,.inr rfl,hb⟩

theorem MinBad.ninety_nine_le (h : MinBad P Q) : 99 ≤ Q.totalDegree := by
  by_contra! hn
  have := (h.degree99 (by omega)).2.1
  omega

theorem jc2_le_98 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 98 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 99 ≤ 98 by decide) (h.ninety_nine_le.trans hd)

end J2
