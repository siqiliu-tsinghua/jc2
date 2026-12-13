module

public import J2.Degree98
public import J2.NinetyNine.SixEnd
public import J2.NinetyNine.EightEnd

/-! # The Jacobian conjecture in two variables through degree 100 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.one_hundred_one_le (h : MinBad P Q) : 101 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,F,G,H,z,k,hk,hb⟩ := h.degree99 (by omega)
  obtain ⟨_,_,_,_,_,hd⟩ := NinetyNine.input hb
  rcases hk with rfl|rfl
  · exact hd.no_six
  · exact hd.no_eight

theorem jc2_le_100 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 100 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 101 ≤ 100 by decide) (h.one_hundred_one_le.trans hd)

end J2
