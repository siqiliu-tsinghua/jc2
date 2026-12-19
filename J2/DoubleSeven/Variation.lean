module

public import J2.TwoTwentyEight.Transport
public import J2.GD.CubicVariation

/-! # The homogeneous second variation of the two-to-three angular equation -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

/-- The first and second variations after removing a constant multiple
of the small output. The two rows are scaled by two and four. -/
structure Variation (A B a b D E : K[X]) (u w J : K) : Prop where
  deg : A.natDegree = 14
  degB : B.natDegree = 21
  degA₁ : a.natDegree ≤ 15
  degA₂ : D.natDegree ≤ 16
  unit : 2*A*derivative B-3*derivative A*B = C (2*J)
  nonzero : J ≠ 0
  first : a = 2*(C u+C w*X^2)*derivative A-2*C w*X*A
  other : b = 2*(C u+C w*X^2)*derivative B-3*C w*X*B
  one : a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0
  two : -3*derivative D*B+2*A*derivative E-derivative A*E+
    a*derivative b-2*derivative a*b = 0

def correction (u w : K) (n : ℕ) (a D : K[X]) : K[X] :=
  2*D-(2*(C u+C w*X^2)*derivative a-(n:K[X])*C w*X*a)

omit [CharZero K] in
private theorem deriv_row (h : a = 2*(C u+C w*X^2)*derivative A-C c*C w*X*A) :
    derivative a = 2*(C u+C w*X^2)*derivative (derivative A) +
      (4-C c)*C w*X*derivative A-C c*C w*A := by
  rw [h]
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_X,
    derivative_C,derivative_ofNat]
  norm_num [map_ofNat]; ring

set_option maxHeartbeats 650000 in
omit [CharZero K] in
theorem homogeneous_of_rows
    (first : a = 2*(C u+C w*X^2)*derivative A-2*C w*X*A)
    (other : b = 2*(C u+C w*X^2)*derivative B-3*C w*X*B)
    (one : a*derivative B-3*derivative a*B+2*A*derivative b-2*derivative A*b = 0)
    (two : -3*derivative D*B+2*A*derivative E-derivative A*E+
      a*derivative b-2*derivative a*b = 0) :
    -3*derivative (correction u w 1 a D)*B+
      2*A*derivative (correction u w 2 b E)-derivative A*correction u w 2 b E = 0 := by
  have ha := deriv_row (c := 2) (A := A) (a := a) (u := u) (w := w)
    (by rw [map_ofNat]; exact first)
  have hb := deriv_row (c := 3) (A := B) (a := b) (u := u) (w := w)
    (by rw [map_ofNat]; exact other)
  rw [map_ofNat] at ha hb
  have ht := congrArg derivative one
  simp only [derivative_sub,derivative_add,derivative_mul,derivative_ofNat,map_zero,
    zero_mul,zero_add] at ht
  unfold correction
  simp only [Nat.cast_one,Nat.cast_ofNat,derivative_sub,derivative_mul,derivative_add,
    derivative_pow,derivative_ofNat,derivative_X,derivative_C]
  norm_num [map_ofNat]
  linear_combination 2*two-2*(C u+C w*X^2)*ht-C w*X*one -
    derivative b*first + 2*derivative a*other - a*hb + 2*b*ha

omit [CharZero K] in
theorem Variation.homogeneous (v : Variation A B a b D E u w J) :
    -3*derivative (correction u w 1 a D)*B+
      2*A*derivative (correction u w 2 b E)-derivative A*correction u w 2 b E = 0 := by
  exact homogeneous_of_rows v.first v.other v.one v.two

theorem Variation.shape (v : Variation A B a b D E u w J) :
    ∃ (V : K[X]) (s : K), V.natDegree ≤ 3 ∧
      3*correction u w 1 a D = 3*V*derivative A-2*derivative V*A+C s ∧
      correction u w 2 b E = V*derivative B-derivative V*B := by
  apply GD.cubic_variation (by rw [v.deg]; decide) (by rw [v.degB,v.deg]) v.unit
    (mul_ne_zero (by norm_num) v.nonzero) v.homogeneous
  have hd := v.degA₂
  have ha := v.degA₁
  have ht := natDegree_derivative_le a
  rw [v.deg,correction]
  compute_degree; omega

end J2.DoubleSeven
