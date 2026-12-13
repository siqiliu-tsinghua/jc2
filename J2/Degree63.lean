module

public import J2.Sieve.Search

/-! # The first surviving edge has bidegree (48,64) -/

@[expose] public section
namespace J2

/-- The entire search, checked by reduction in the Lean kernel. -/
theorem Sieve.search64 : Sieve.search 64 = [⟨3,4,⟨12,4,4,1,4,3,3⟩⟩] := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

/-- Normalized input for the first triple case of §2.1. -/
theorem MinBad.degree64 (h : MinBad P Q) (hd : Q.totalDegree ≤ 64) :
    P.totalDegree = 48 ∧ Q.totalDegree = 64 ∧
      ∃ F G H : Plane K, ∃ z : K, Branch F G H z 16 3 4 12 4 4 1 4 3 3 := by
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,hf,hg⟩ := h.branch
  have hw := hb.mem (hg.trans_le hd)
  rw [Sieve.search64,List.mem_singleton] at hw
  cases hw
  have hu := hb.degrees.left
  have hv := hb.degrees.right
  have := hb.edge.limit
  have he : g = 16 := by omega
  subst g
  exact ⟨by omega,by omega,F,G,H,z,hb⟩

theorem MinBad.sixty_four_le (h : MinBad P Q) : 64 ≤ Q.totalDegree := by
  rcases le_total 64 Q.totalDegree with h'|h'
  · exact h'
  · exact (h.degree64 h').2.1.ge

theorem jc2_le_63 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 63 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 64 ≤ 63 by decide) (h.sixty_four_le.trans hd)

end J2
