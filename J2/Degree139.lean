module

public import J2.OneThirtyFive.Remaining
public import J2.Eightfold.End

/-! # Elimination of the three degree 135 columns and the degree 139 theorem -/

@[expose] public section
namespace J2

theorem MinBad.one_hundred_forty_le {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} (h : MinBad P Q) : 140 ≤ Q.totalDegree := by
  by_contra! hn
  obtain ⟨_,_,_,_,_,_,hb,_⟩ := h.up_to139 (by omega)
  exact Eightfold.exclude hb

theorem jc2_le_139 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] : JC₂ 139 K :=
  jc2_of_no_minBad fun _ _ h hd =>
    (show ¬ 140 ≤ 139 by decide) (h.one_hundred_forty_le.trans hd)

end J2
