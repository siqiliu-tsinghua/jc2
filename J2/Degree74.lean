module

public import J2.Degree64
public import J2.Transfer.Branch

/-! # The first interval after 64 -/

@[expose] public section
namespace J2

theorem Sieve.search74 : Sieve.search 74 = [⟨3,4,⟨12,4,4,1,4,3,3⟩⟩] := by decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.seventy_five_le (h : MinBad P Q) : 75 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,_,hg⟩ := h.branch
  have hw := hb.mem (hg.trans_le (by omega : Q.totalDegree ≤ 74))
  rw [Sieve.search74,List.mem_singleton] at hw
  cases hw
  have := h.sixty_five_le
  have := hb.step_gcd
  have := hb.degrees.right
  omega

theorem jc2_le_74 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 74 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 75 ≤ 74 by decide) (h.seventy_five_le.trans hd)

end J2
