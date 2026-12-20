module

public import J2.DoubleOctuple.Fit
public import J2.FourClusters.Curve

/-! # Restriction to the two polynomial approximations of the quadratic roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleOctuple
open Polynomial Residue FourClusters

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B D u p : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

omit [CharZero K] [IsAlgClosed K]

theorem along_slide (G : Plane K) (D u : K[X]) :
    atCurve u (slide D G) = atCurve (D+u) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [slide]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change atCurve u (slide D (p*x K)) = atCurve _ (p*x K)
      simp [ih]
    change atCurve u (slide D (p*y K)) = atCurve _ (p*y K)
    simp [ih,add_comm]

theorem large_curve (G : Plane K) (L : K[X]) :
    atCurve (X^2 * expand K 3 L) (zoom 13 3 G) = expand K 3 (atCurve (X^5*L) G) := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [zoom]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i ih =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change atCurve _ (zoom 13 3 (p*x K)) = expand K 3 (atCurve _ (p*x K))
      rw [map_mul,map_mul,ih,show zoom 13 3 (x K) = x K^3 from subst_x ..]
      simp
    change atCurve _ (zoom 13 3 (p*y K)) = expand K 3 (atCurve _ (p*y K))
    rw [map_mul,map_mul,ih,show zoom 13 3 (y K) = x K^13*y K from subst_y ..]
    simp only [map_mul,map_pow,atCurve_x,atCurve_y,expand_X]
    ring

theorem curve_high (hp : x K^n ∣ zoom 13 3 (slide A P)) (ha : X^5 ∣ D+u-A)
    (hm : 3*m < n+3) : X^m ∣ atCurve u (slide D P) := by
  obtain ⟨L,hL⟩ := ha
  have hh := map_dvd (atCurve (X^2*expand K 3 L)) hp
  rw [map_pow,atCurve_x,large_curve,along_slide,show A+X^5*L = D+u by linear_combination -hL] at hh
  rw [along_slide,X_pow_dvd_iff]
  intro i hi
  rw [← coeff_expand_mul (by decide : 0 < 3)]
  exact X_pow_dvd_iff.mp hh _ (by omega)

theorem slide_bound (hD : D.natDegree ≤ 2) (hp : Bound (dir 1 2) P n) :
    Bound (dir 1 2) (slide D P) n :=
  hp.subst (bound_x _ _) ((bound_y _ _).add (along_degree hD _))

theorem slide_jac (hj : localJac 88 132 P Q = MvPolynomial.C J*x K^214) (D : K[X]) :
    localJac 88 132 (slide D P) (slide D Q) = MvPolynomial.C J*x K^214 := by
  rw [slide,localJac_subst_y,hj]
  simp [y,along_dy]

end J2.DoubleOctuple
