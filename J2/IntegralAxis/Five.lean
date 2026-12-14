module

public import J2.IntegralAxis.Cert.FiveOne
public import J2.IntegralAxis.Cert.FiveZero
public import J2.IntegralAxis.Cert.FiveRes4
public import J2.IntegralAxis.Cert.FiveRes6

/-! # Exclusion of the integral angular model of root degree 5 -/

@[expose] public section
namespace J2.IntegralAxis
open Polynomial Cert

variable {K : Type*} [Field K] {f g φ : Polynomial K} {s u a b c : K}

theorem Reduced.no_five [CharP K 61] (h : Reduced 5 s u a b c f g φ) : False := by
  have hn : (17:K) ≠ 0 := by
    exact_mod_cast Good.natCast_nonzero (K := K) (p := 61) (by decide : 0 < 17) (by decide)
  rcases h.cases (by decide) (by decide) hn with h|h|⟨i,hi,hj,h⟩
  · exact FiveZero.impossible h
  · exact FiveOne.impossible h
  interval_cases i
  · exact FiveRes4.impossible6 h
  · exact FiveRes6.impossible7 h
  · exact FiveRes6.impossible8 h
  · exact FiveRes4.impossible9 h

theorem Model.no_five [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {R : Polynomial K} {J : K} (h : Model 2 5 P Q R J) : False := by
  apply h.five_layout.exclude (p := 61) (by decide) (by decide) (by decide)
  intro E _ _ _ _ _ _ _ _ _ _ _ h'
  exact h'.no_five

end J2.IntegralAxis
