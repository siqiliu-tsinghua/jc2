module

public import J2.AxisEight.Trace

/-! # Excluding the single octuple cubic–quartic branch -/

@[expose] public section
noncomputable section
namespace J2.AxisEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem branch (h : Branch P Q H z 81 3 4 72 9 9 1 9 8 8) : False := by
  obtain ⟨U,V,R,J,hm⟩ := model h
  obtain ⟨A,B,j,hs⟩ := straight hm
  obtain ⟨S,r,hc,hr,he⟩ := hs.spectrum
  exact impossible hc hr he

end J2.AxisEight
