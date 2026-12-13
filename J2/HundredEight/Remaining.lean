module

public import J2.Degree107
public import J2.HundredEight.Corner
public import J2.HundredEight.Three
public import J2.HundredEight.FourTerminal

/-! # The remaining branch in degree 108 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.grid_normal {lo hi : ℕ} (h : MinBad P Q)
    (hl : lo ≤ Q.totalDegree) (hh : Q.totalDegree ≤ hi) :
    ∃ F G H : Plane K, ∃ (z : K) (g r s M B u v D c k : ℕ),
      Branch F G H z g r s M B u v D c k ∧
      (⟨g,⟨r,s,⟨M,B,u,v,D,c,k⟩⟩⟩ : Sieve.Candidate) ∈ Sieve.gridCases lo hi ∧
      F.totalDegree = P.totalDegree ∧ G.totalDegree = Q.totalDegree ∧
      ∃ A b, Normal F G r s A b ∧ A+b = g := by
  obtain ⟨F,G,r,s,A,b,M₀,w,hf,hg⟩ := h.centered
  obtain ⟨H,z,M,B,u,v,D,c,k,hb⟩ := w.branch
  have hw := hb.candidate w.toNormal (hl.trans_eq hg.symm) (hg.trans_le hh)
  exact ⟨F,G,H,z,A+b,r,s,M,B,u,v,D,c,k,hb,
    List.mem_filter.mpr ⟨hw,hb.chart.gridTree (grid_one _) (grid_one _) le_rfl⟩,
    hf,hg,A,b,w.toNormal,rfl⟩

theorem MinBad.up_to119 (h : MinBad P Q) (hd : Q.totalDegree ≤ 119) :
    (P.totalDegree = 80 ∧ Q.totalDegree = 112 ∧
      ∃ F G H : Plane K, ∃ z, Branch F G H z 16 5 7 12 4 4 1 4 3 3) ∨
    (P.totalDegree = 72 ∧ Q.totalDegree = 108 ∧
      ∃ F G H : Plane K, ∃ z, Branch F G H z 36 2 3 28 8 4 1 4 3 7) := by
  obtain ⟨F,G,H,z,_,_,_,_,_,_,_,_,_,_,hb,hw,hf,hg,A,b,w,he⟩ :=
    h.grid_normal h.one_hundred_one_le hd
  rw [Sieve.to119] at hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rw [← hf,← hg,hb.degrees.left,hb.degrees.right]
  rcases hw with e|e|e|e|e|e <;> cases e
  · exact .inl ⟨rfl,rfl,F,G,H,z,hb⟩
  · exact (HundredEight.exclude24 hb w he (.inl rfl)).elim
  · exact (HundredEight.exclude24 hb w he (.inr rfl)).elim
  · exact (HundredEight.Four.exclude28_four hb).elim
  · exact .inr ⟨rfl,rfl,F,G,H,z,hb⟩
  · exact (HundredEight.exclude30 hb).elim

end J2
