module

public import J2.Degree191
public import J2.OneNinetyTwo.Last
public import J2.TwoSeven.Powers

/-! # The Jacobian conjecture through degree 195 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem TwoSeven.exclude (h : Branch P Q H z 64 2 3 28 8 4 1 4 3 7)
    (hc : Centered P Q 2 3 56 8 28) : False := by
  obtain ⟨T,hT⟩ := hc.toNormal.horizontal_data
  obtain ⟨t,g⟩ := both hT hc
  obtain ⟨U,V,d,J,g'⟩ := joint g h
  obtain ⟨A,U',V',a,c,hA,g''⟩ := g'.point
  obtain ⟨U₀,V₀,a₀,b₀,red⟩ := g''.normalize
  exact red.contradiction

theorem MinBad.one_hundred_ninety_six_le (h : MinBad P Q) : 196 ≤ Q.totalDegree := by
  apply h.skip (lo := 192) (hi := 195) h.one_hundred_ninety_two_le
  apply OneNinetyTwo.reduce
  intro P Q H z g
  exact TwoSeven.exclude g.toBranch g.centered

theorem jc2_le_195 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 195 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 196 ≤ 195 by decide) (h.one_hundred_ninety_six_le.trans hd)

end J2
