module

public import J2.Nineteen380.Resonance

/-! # The six triple points at height nineteen -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K] {f g φ : K[X]} {s u a b x : K}

theorem impossible (h : Window f g φ s u a b) : False := by
  rcases h.diagonal with ha|ha
  · exact h.excludeFourth (h.normal (by norm_num [ha] : a = ((4:ℕ)-3:K)*s^2))
  exact h.excludeFifth (h.normal (by norm_num [ha] : a = ((5:ℕ)-3:K)*s^2)) rfl

theorem second [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (g : Branch P Q H z 76 2 5 57 19 19 6 19 13 3) : False := by
  obtain ⟨_,_,_,_,hm⟩ := quadratic g
  obtain ⟨_,_,_,_,_,_,_,_,_,hr⟩ := motion hm
  obtain ⟨_,_,_,_,_,_,_,hw⟩ := hr.window
  exact impossible hw

end J2.Nineteen380
