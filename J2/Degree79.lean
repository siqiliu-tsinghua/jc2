module

public import J2.Degree74
public import J2.Double.Cubic75
public import J2.Double.Quadratic75
public import J2.Double.Input

/-! # Closing both roots at (50,75) -/

@[expose] public section
namespace J2

theorem Sieve.search79 : Sieve.search 79 =
    [⟨3,4,⟨12,4,4,1,4,3,3⟩⟩,⟨2,3,⟨20,5,5,1,5,4,2⟩⟩,⟨2,3,⟨20,5,5,1,5,4,3⟩⟩] := by
  decide +kernel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem Branch.exclude75_two (h : Branch P Q H z 25 2 3 20 5 5 1 5 4 2) : False := by
  obtain ⟨U,V,f,J,h'⟩ := Double.input75_two h
  obtain ⟨S,T,L,G,hs⟩ := h'.small (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Double.Cubic.no75 hs

theorem Branch.exclude75_three (h : Branch P Q H z 25 2 3 20 5 5 1 5 4 3) : False := by
  obtain ⟨U,V,f,J,h'⟩ := Double.input75_three h
  obtain ⟨S,T,L,G,hs⟩ := h'.small (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Double.Quadratic.no75 hs

theorem MinBad.eighty_le (h : MinBad P Q) : 80 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨F,G,H,z,g,r,s,M,B,u,v,D,c,k,hb,_,hg⟩ := h.branch
  have hw := hb.mem (hg.trans_le (by omega : Q.totalDegree ≤ 79))
  rw [Sieve.search79,List.mem_cons,List.mem_cons,List.mem_singleton] at hw
  have hlo := h.seventy_five_le
  rcases hw with hh|hh|hh <;> cases hh <;>
    have := hb.step_gcd <;> have := hb.degrees.right
  · omega
  · obtain rfl : g = 25 := by omega
    exact hb.exclude75_two
  · obtain rfl : g = 25 := by omega
    exact hb.exclude75_three

theorem jc2_le_79 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 79 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 80 ≤ 79 by decide) (h.eighty_le.trans hd)

end J2
