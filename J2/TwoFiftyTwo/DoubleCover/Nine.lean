module

public import J2.TwoFiftyTwo.DoubleCover.Positive
public import J2.TwoFiftyTwo.DoubleCover.Negative
public import J2.TwoFiftyTwo.DoubleCover.Odd.Close

/-! # Exclusion of the ninefold point on the double cover -/

@[expose] public section
namespace J2.TwoFiftyTwo.DoubleCover

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

omit [IsAlgClosed K] in
theorem Data.exclude {σ : ℕ → K} (g : Data σ) : False := by
  rcases g.cases with h|h|h
  · exact Odd.exclude g h
  · exact Positive.exclude g h
  · exact Negative.exclude g h

theorem eighteenth (g : Routed P Q H z 2 3 63 21 63 21 7 2 21 5 9 ⟨63,21,[]⟩) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := model g.toBranch
  obtain ⟨_,_,_,p⟩ := h.monic
  obtain ⟨_,_,_,r⟩ := p.frame
  obtain ⟨_,_,_,_,_,_,_,_,_,n⟩ := r.normalize
  exact n.data.exclude

end J2.TwoFiftyTwo.DoubleCover
