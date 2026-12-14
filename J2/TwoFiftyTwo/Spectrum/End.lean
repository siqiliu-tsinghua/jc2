module

public import J2.TwoFiftyTwo.Spectrum.Laws

/-! # Exclusion of the five by twelve branch -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Spectrum

variable {K : Type*} [Field K] {P Q H : Plane K} {a z c d e J : K}

theorem Normal.impossible [CharZero K] (h : Normal P Q a c d e J) : False := by
  have hz := Laws.zero h.solution h.start
  rw [read_origin] at hz
  exact h.an hz

theorem third [CharZero K] [IsAlgClosed K]
    (g : Routed P Q H z 5 12 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩) : False := by
  obtain ⟨U,V,a,c,d,e,J,h⟩ := pair g
  obtain ⟨S,T,A,C,D,E,j,s⟩ := h.normalize
  exact s.impossible

end J2.TwoFiftyTwo.Spectrum
