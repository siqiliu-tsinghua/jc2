module

public import J2.FourFive.Third

/-! # Exclusion of the fourfold center of the (144,180) branch -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Check

variable {K : Type*} [Field K] [CharZero K] {p q r : Polynomial K} {f g h z : K}
  {P Q H : Plane K}

theorem Reduced.impossible (t : Reduced p q r f g h) : False := by
  obtain ⟨h₁,h₂⟩ := Replay.gone (Replay.coefficients t).ready
  rw [value_prime _ (by decide : Nat.Prime 17)] at h₁
  rw [value_prime _ (by decide : Nat.Prime 31)] at h₂
  exact t.nontrivial h₁ h₂

theorem exclude [IsAlgClosed K] (b : Branch P Q H z 36 4 5 30 6 6 1 6 5 4) : False := by
  obtain ⟨U,V,F,J,c⟩ := input b
  obtain ⟨a,G,j,w⟩ := c.system
  obtain ⟨_,_,_,_,_,_,t⟩ := w.reduce
  exact t.impossible

end J2.FourFive
