module

public import J2.Local.Descent
public import J2.Local.TurnJac
public import J2.Univariate.Reverse

/-! # The reversed border and its root multiplicities -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {m n : ℕ} {E F : ℤ} {z : K}

open MvPolynomial in
theorem Bound.turn_border_eq (hp : Bound ordinary P m) :
    border (turn m P) = (border P).reflect m := by
  ext k
  rw [Polynomial.coeff_reflect,P.as_sum,map_sum,map_sum,map_sum,
    Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  have hle := hp d hd
  rw [wt_ordinary,degree_pair] at hle
  rw [turn_monomial,monomial_pair,monomial_pair,idx_left,idx_right]
  by_cases hx : d 0 = 0
  · simp only [map_mul,map_pow,border_C,border_y,hx,pow_zero,one_mul,
      Polynomial.coeff_C_mul_X_pow,wt_ordinary,degree_pair,zero_add]
    have heq : k = ((m:ℤ)-(d 1:ℤ)).toNat ↔ Polynomial.revAt m k = d 1 := by
      rw [show ((m:ℤ)-(d 1:ℤ)).toNat = Polynomial.revAt m (d 1) by
        rw [Polynomial.revAt_le (by omega)]; omega]
      constructor
      · rintro rfl; exact Polynomial.revAt_invol
      · intro h; rw [← h,Polynomial.revAt_invol]
    simp only [heq]
  · simp [hx]

open MvPolynomial in
theorem turn_source_pow (hp : Bound ordinary P E) (hq : Bound ordinary Q F)
    {j : K} (hj : localJac E F P Q = C j*x K^n) (hn : E+F = (n:ℤ)+m+2) :
    localJac E F (turn E P) (turn F Q) = C (-j) * (x K^n * y K^m) := by
  apply mul_left_cancel₀ (show y K ≠ 0 from X_ne_zero _)
  rw [turn_bracket hp hq,hj,
    show -(y K * (C j*x K^n)) = C (-j) * (x K^n*y K^1) by rw [map_neg]; ring,
    turn_term,hn,show ((n:ℤ)+m+2-n-↑(1:ℕ)).toNat = m+1 by omega,pow_succ]
  ring

end J2
