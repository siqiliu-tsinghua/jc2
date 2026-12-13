module

public import J2.NinetyNine.SixNormalize
public import J2.Double.Square

/-! # The squarefree border in the sixfold branch -/

@[expose] public section
namespace J2.NinetyNine.Six

theorem Frame.square {K : Type*} [Field K] {P Q : Plane K}
    {N : ℕ} {f : Polynomial K} {J : K} (h : Frame N P Q f J) : Double.Square P Q f :=
  ⟨h.sep,h.first,h.second⟩

end J2.NinetyNine.Six
