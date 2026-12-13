module

public import J2.Degree111
public import J2.Direct.TwoEnd

/-! # The direct triple closes the remaining degree below 120 -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_twenty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 120 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,hb⟩ := h.only112 (by omega)
  exact Direct.Two.exclude hb

theorem jc2_le_119 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 119 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 120 ≤ 119 by decide) (h.one_hundred_twenty_le.trans hd)

end J2
