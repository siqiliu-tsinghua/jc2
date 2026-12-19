module

public import J2.ThreeEightyFour.AtlasDual

/-! # Expanding the quadratic term in degrees two and three -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A B P Q D E T F a b : K[X]} {q n i : ℕ} {c : K}

private theorem var_add (n : ℕ) (A P Q : K[X]) :
    variation n A (P+Q) = variation n A P+variation n A Q := by
  simp only [variation,map_add,divX_add]
  ring

private theorem var_mul (c : K) (n : ℕ) (A P : K[X]) :
    variation n A (C c*P) = C c*variation n A P := by
  simp only [variation,derivative_C_mul,divX_C_mul]
  ring

theorem quad_add_left (a b A D P Q R : K[X]) :
    quadratic a b A D (P+Q) R = quadratic a b A D P R+quadratic a b A D Q R := by
  unfold quadratic squareRow
  rw [var_add,map_add,← coeff_add]
  apply congrArg (fun x : K[X] => x.coeff 36)
  ring

theorem quad_add_right (a b A D P Q R : K[X]) :
    quadratic a b A D R (P+Q) = quadratic a b A D R P+quadratic a b A D R Q := by
  unfold quadratic squareRow
  rw [var_add,var_add,map_add,← coeff_add]
  apply congrArg (fun x : K[X] => x.coeff 36)
  ring

theorem quad_mul_left (c : K) (a b A D P Q : K[X]) :
    quadratic a b A D (C c*P) Q = c*quadratic a b A D P Q := by
  unfold quadratic squareRow
  rw [var_mul,derivative_C_mul,← coeff_C_mul]
  apply congrArg (fun x : K[X] => x.coeff 36)
  ring

theorem quad_mul_right (c : K) (a b A D P Q : K[X]) :
    quadratic a b A D P (C c*Q) = c*quadratic a b A D P Q := by
  unfold quadratic squareRow
  rw [var_mul,var_mul,derivative_C_mul,← coeff_C_mul]
  apply congrArg (fun x : K[X] => x.coeff 36)
  ring

theorem quad2 (a b A D : K[X]) (h : P.natDegree ≤ 2) :
    quadratic a b A D P P =
      P.coeff 0*P.coeff 0*quadratic a b A D (X^0) (X^0)+
      P.coeff 0*P.coeff 1*(quadratic a b A D (X^0) (X^1)+quadratic a b A D (X^1) (X^0))+
      P.coeff 1*P.coeff 1*quadratic a b A D (X^1) (X^1)+
      P.coeff 0*P.coeff 2*(quadratic a b A D (X^0) (X^2)+quadratic a b A D (X^2) (X^0))+
      P.coeff 1*P.coeff 2*(quadratic a b A D (X^1) (X^2)+quadratic a b A D (X^2) (X^1))+
      P.coeff 2*P.coeff 2*quadratic a b A D (X^2) (X^2) := by
  have he := as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le h)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  conv_lhs => rw [he]
  simp only [quad_add_left,quad_add_right,quad_mul_left,quad_mul_right]
  ring

theorem quad3 (a b A D : K[X]) (h : P.natDegree ≤ 3) :
    quadratic a b A D P P =
      P.coeff 0*P.coeff 0*quadratic a b A D (X^0) (X^0)+
      P.coeff 0*P.coeff 1*(quadratic a b A D (X^0) (X^1)+quadratic a b A D (X^1) (X^0))+
      P.coeff 1*P.coeff 1*quadratic a b A D (X^1) (X^1)+
      P.coeff 0*P.coeff 2*(quadratic a b A D (X^0) (X^2)+quadratic a b A D (X^2) (X^0))+
      P.coeff 1*P.coeff 2*(quadratic a b A D (X^1) (X^2)+quadratic a b A D (X^2) (X^1))+
      P.coeff 2*P.coeff 2*quadratic a b A D (X^2) (X^2)+
      P.coeff 0*P.coeff 3*(quadratic a b A D (X^0) (X^3)+quadratic a b A D (X^3) (X^0))+
      P.coeff 1*P.coeff 3*(quadratic a b A D (X^1) (X^3)+quadratic a b A D (X^3) (X^1))+
      P.coeff 2*P.coeff 3*(quadratic a b A D (X^2) (X^3)+quadratic a b A D (X^3) (X^2))+
      P.coeff 3*P.coeff 3*quadratic a b A D (X^3) (X^3) := by
  have he := as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le h)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at he
  conv_lhs => rw [he]
  simp only [quad_add_left,quad_add_right,quad_mul_left,quad_mul_right]
  ring

end J2.ThreeEightyFour.Atlas
