module

public import J2.Degree134
public import J2.OneThirtyFive.Four
public import J2.OneThirtyFive.Short

/-! # The single eightfold configuration left through degree 139 -/

@[expose] public section
namespace J2

theorem MinBad.up_to139 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) (hd : Q.totalDegree ≤ 139) :
    P.totalDegree = 90 ∧ Q.totalDegree = 135 ∧
      ∃ F G H : Plane K, ∃ z : K, Branch F G H z 45 2 3 33 12 3 1 3 2 8 ∧ Normal F G 2 3 33 12 := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hw,hf,hg,A,b,w,he⟩ :=
    h.grid_normal h.one_hundred_thirty_five_le hd
  have ht : (⟨g,r,s,M,B,u,v,D,c,k⟩ : Sieve.Candidate) ∈ Sieve.rigidCases 135 139 :=
    List.mem_filter.mpr ⟨hw,hb.rigidTest⟩
  rw [Sieve.to139] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with i|i|i <;> cases i
  · exact (OneThirtyFive.exclude24 hb w he).elim
  · have h₁ := hb.height_le w
    have h₂ := hb.slope_le w
    rw [show A = 33 by omega,show b = 12 by omega] at w
    rw [← hf,← hg,hb.degrees.left,hb.degrees.right]
    exact ⟨rfl,rfl,F,G,H,z,hb,w⟩
  · exact (OneThirtyFive.exclude36 hb).elim

end J2
