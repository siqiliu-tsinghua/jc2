module

public import J2.TwoFiftyFive.Nine.Exclude

/-! # Eliminating all reverse labels of the conjugate ninefold corner -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem first (h : Branch P Q H z 85 2 3 60 25 5 2 5 3 9) : False := by
  obtain ⟨_,_,_,_,_,_,h₀⟩ := Nine.input h
  obtain ⟨_,_,_,hc,hp,hq⟩ := h₀.lower
  obtain ⟨_,hs⟩ := hc.quintic hp hq
  obtain ⟨_,_,_,_,ht⟩ := hs.terminal
  exact ht.impossible

end J2.TwoFiftyFive
