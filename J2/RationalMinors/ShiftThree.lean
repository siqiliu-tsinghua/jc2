module

public import J2.RationalMinors.Shift

/-! # Polynomial translation of five consecutive moments -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

/-- Translation by a polynomial preserves the third leading Hankel determinant. -/
theorem shift_three (t : Table P Q B m N 2 M) (hm : 0 < m) (p : K[X]) :
    ∃ L, Table (translateY p P) (translateY p Q) (translateY p B) m N 2 L ∧
      (principal L 3).det = (principal M 3).det := by
  have h0 := moved (t 0 (by decide)) hm p
  have h1 := moved (t 1 (by decide)) hm p
  have h2 := moved (t 2 (by decide)) hm p
  have h3 := moved (t 3 (by decide)) hm p
  have h4 := moved (t 4 (by decide)) hm p
  have v1 := h1.add (mult h0 (-p))
  have v2 := ((h2.add (mult h1 (-2*p))).add (mult h0 (p^2)))
  have v3 := (((h3.add (mult h2 (-3*p))).add (mult h1 (3*p^2))).add (mult h0 (-(p^3))))
  have v4 := ((((h4.add (mult h3 (-4*p))).add (mult h2 (6*p^2))).add (mult h1 (-4*p^3))).add (mult h0 (p^4)))
  let L (i : ℕ) :=
    if i = 0 then M 0
    else if i = 1 then M 1 + (-p)*M 0
    else if i = 2 then M 2 + (-2*p)*M 1 + (p^2)*M 0
    else if i = 3 then M 3 + (-3*p)*M 2 + (3*p^2)*M 1 + (-(p^3))*M 0
    else M 4 + (-4*p)*M 3 + (6*p^2)*M 2 + (-4*p^3)*M 1 + (p^4)*M 0
  refine ⟨L,?_,?_⟩
  · intro j hj
    interval_cases j
    · simpa [L] using h0
    · convert v1 using 2
      simp only [map_mul,map_pow,translateY,subst_y,map_neg]
      ring
      rfl
    · convert v2 using 2
      simp only [map_mul,map_pow,translateY,subst_y,map_neg,map_ofNat]
      ring
      rfl
    · convert v3 using 2
      simp only [map_mul,map_pow,translateY,subst_y,map_neg,map_ofNat]
      ring
      rfl
    · convert v4 using 2
      simp only [map_mul,map_pow,translateY,subst_y,map_neg,map_ofNat]
      ring
      rfl
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  norm_num [principal,block,L]
  ring

end J2.RationalMinors
