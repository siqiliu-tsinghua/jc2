module

public import J2.FoldPlane.Dilation
public import J2.Good.Primitive
public import J2.Good.Plane

/-! # Specialization of the tangential differential identity -/

@[expose] public section
noncomputable section
namespace J2.FoldPlane
open MvPolynomial Residue Fold

open Good IsLocalRing

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {P Q A B T : Plane K} {H : Polynomial K}
    {P' Q' A' B' T' : Plane (ResidueField O)} {H' : Polynomial (ResidueField O)}
    {n i : ℕ}

theorem red_x (h : RedPlane O P P') (i : ℕ) :
    RedPoly O (coeffX P i) (coeffX P' i) := by
  apply RedPoly.of_coeff
  intro k
  rw [coeffX_coeff,coeffX_coeff]
  exact h.coeff i k

theorem red_head (h : RedPlane O P P') : RedPoly O (border P) (border P') := by
  simpa only [coeffX_zero] using red_x h 0

theorem red_y (O : ValuationSubring K) : RedPlane O (y K) (y (ResidueField O)) :=
  ⟨y O,map_X _ _,map_X _ _⟩

theorem red_ofNat (O : ValuationSubring K) (n : ℕ) [n.AtLeastTwo] :
    RedPlane O (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n,map_ofNat _ _,map_ofNat _ _⟩

theorem red_along (h : RedPlane O A A') (g : RedPlane O P P') :
    RedPlane O (alongA A P) (alongA A' P') :=
  ((h.deriv 1).mul (g.deriv 0)).sub ((h.deriv 0).mul (g.deriv 1))

theorem red_test (ha : RedPlane O A A') (ht : RedPlane O T T') (hb : RedPlane O B B') :
    RedPlane O (test A T B) (test A' T' B') :=
  (((red_ofNat O 4).mul (ht.pow 2)).mul (red_along ha (red_along ha hb))).sub
    (hb.mul ((((red_ofNat O 2).mul ht).mul (red_along ha (red_along ha ht))).sub
      ((red_along ha ht).pow 2)))

theorem red_low (O : ValuationSubring K) (h : Bound (axis 0) P 2)
    (g : ∀ i : ℕ, i < 3 → ∃ f, RedPoly O (coeffX P i) f) :
    ∃ P', RedPlane O P P' := by
  apply RedPlane.of_entry
  intro i j
  rw [← coeffX_coeff]
  by_cases hi : i < 3
  · obtain ⟨f,hf⟩ := g i hi
    exact (hf.coeff _).mem
  rw [h.coeffX_zero (by omega),Polynomial.coeff_zero]
  exact zero_mem _

theorem red_zero (h : RedPlane O P P') (i : ℕ) (hi : RedPoly O (coeffX P i) 0) :
    coeffX P' i = 0 := (red_x h _).eq hi rfl

theorem red_poly_zero (O : ValuationSubring K) : RedPoly O 0 0 :=
  ⟨0,Polynomial.map_zero _,Polynomial.map_zero _⟩

theorem red_zero_rows (h : ∀ i < n, RedPoly O (coeffX P i) 0)
    (hp : RedPlane O P P') : x (ResidueField O)^n ∣ P' := by
  apply tab_dvd
  intro k i hi
  rw [tab,← coeffX_coeff,red_zero hp i (h i hi),Polynomial.coeff_zero]

end J2.FoldPlane
