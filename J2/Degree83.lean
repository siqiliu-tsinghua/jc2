module

public import J2.Degree79
public import J2.Double.Quadratic84
public import J2.Sieve.Heights

/-! # Only one endpoint remains up to 87 -/

@[expose] public section
namespace J2

theorem Sieve.to87 : Sieve.casesBetween 80 87 =
    [⟨28,2,3,21,7,4,1,7,3,5⟩,⟨28,2,3,21,7,7,2,7,5,2⟩] := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.degree84 (h : MinBad P Q) (hd : Q.totalDegree ≤ 87) :
    P.totalDegree = 56 ∧ Q.totalDegree = 84 ∧
      ∃ F G H : Plane K, ∃ z : K, Branch F G H z 28 2 3 21 7 7 2 7 5 2 := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hw,hf,hg⟩ := h.candidate h.eighty_le hd
  rw [Sieve.to87,List.mem_cons,List.mem_singleton] at hw
  rcases hw with h₁|h₁ <;> cases h₁
  · exact (Double.Quadratic.exclude84 hb).elim
  · exact ⟨hf.symm.trans hb.degrees.left,hg.symm.trans hb.degrees.right,F,G,H,z,hb⟩

theorem MinBad.eighty_four_le (h : MinBad P Q) : 84 ≤ Q.totalDegree := by
  by_contra! hn
  have := (h.degree84 (by omega)).2.1
  omega

theorem jc2_le_83 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 83 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 84 ≤ 83 by decide) (h.eighty_four_le.trans hd)

end J2
