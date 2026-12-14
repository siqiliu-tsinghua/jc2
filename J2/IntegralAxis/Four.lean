module

public import J2.IntegralAxis.Cert.FourOne
public import J2.IntegralAxis.Cert.FourZero
public import J2.IntegralAxis.Cert.FourRes3
public import J2.IntegralAxis.Cert.FourRes4

/-! # Exclusion of the integral angular model of root degree 4 -/

@[expose] public section
namespace J2.IntegralAxis
open Polynomial Cert

variable {K : Type*} [Field K] {f g φ : Polynomial K} {s u a b c : K}

theorem Reduced.no_four [CharP K 53] (h : Reduced 4 s u a b c f g φ) : False := by
  have hn : (45:K) ≠ 0 := by
    exact_mod_cast Good.natCast_nonzero (K := K) (p := 53) (by decide : 0 < 45) (by decide)
  rcases h.cases (by decide) (by decide) hn with h|h|⟨i,hi,hj,h⟩
  · exact FourZero.impossible h
  · exact FourOne.impossible h
  interval_cases i
  · exact FourRes3.impossible5 h
  · exact FourRes4.impossible6 h
  · exact FourRes3.impossible7 h

theorem Model.no_four [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {R : Polynomial K} {J : K} (h : Model 3 4 P Q R J) : False := by
  apply h.four_layout.exclude (p := 53) (by decide) (by decide) (by decide)
  intro E _ _ _ _ _ _ _ _ _ _ _ h'
  exact h'.no_four

end J2.IntegralAxis
