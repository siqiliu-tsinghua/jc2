module

public import J2.Degree83
public import J2.Double.Cubic84
public import J2.Double.Even

/-! # Closing (56,84) -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem Branch.exclude84_even (h : Branch P Q H z 28 2 3 21 7 7 2 7 5 2) : False := by
  obtain ⟨U,V,f,J,h'⟩ := Double.Even.input h
  obtain ⟨S,T,L,G,hs⟩ := h'.small (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Double.Cubic.no84 hs

theorem MinBad.eighty_eight_le (h : MinBad P Q) : 88 ≤ Q.totalDegree := by
  by_contra! hd
  obtain ⟨_,_,F,G,H,z,hb⟩ := h.degree84 (by omega)
  exact hb.exclude84_even

theorem jc2_le_87 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 87 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 88 ≤ 87 by decide) (h.eighty_eight_le.trans hd)

end J2
