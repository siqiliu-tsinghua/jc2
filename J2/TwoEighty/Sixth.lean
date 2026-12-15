module

public import J2.FivePair.Finish
public import J2.TwoEighty.Single

/-! # Excluding both multiplicity patterns of the sixth track -/

@[expose] public section
noncomputable section
namespace J2.TwoEighty
open Cover

variable {K : Type*} [Field K] {P Q H G R : Plane K} {f : Polynomial K}
    {J z a b c d t u v : K} {k r s p i : ℕ}

theorem sixth [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z 56 4 5 44 12 4 1 4 3 5) : False := by
  obtain ⟨P,Q,R,f,J,t,g,ht,h₀,h₁,hs⟩ := two_fives h
  obtain ⟨P',Q',R',L,M,H,U,V,W,hh⟩ := FivePair.PairRows.get g ht h₀ h₁ hs
  exact hh.exclude

end J2.TwoEighty
