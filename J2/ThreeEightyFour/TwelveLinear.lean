module

public import J2.ThreeEightyFour.TwelveQuotient

/-! # Reading the two differential equations by shifted coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {h u x y c : K} {D R F : K[X]}

def cell (P : K[X]) (d i : ℕ) : K := if d ≤ i then P.coeff (i-d) else 0

def body (h : K) (P : K[X]) (i : ℕ) : K :=
  cell P 4 i + 2*h*cell P 2 i + 40*(1-h)*cell P 1 i + (h^2+40*(1-h))*P.coeff i

def slope (h : K) (P : K[X]) (i : ℕ) : K :=
  4*cell P 3 i + 4*h*cell P 1 i + 40*(1-h)*P.coeff i

omit [CharZero K] [IsAlgClosed K] in
theorem coeff_cell (P : K[X]) (d i : ℕ) : (X^d*P).coeff i = cell P d i :=
  coeff_X_pow_mul' _ _ _

omit [CharZero K] [IsAlgClosed K] in
theorem coeff_shift_one (P : K[X]) (i : ℕ) : (X*P).coeff i = cell P 1 i := by
  rw [← coeff_cell,pow_one]

omit [CharZero K] [IsAlgClosed K] in
theorem coeff_body (h : K) (P : K[X]) (i : ℕ) : (special h*P).coeff i = body h P i := by
  rw [special_eq]
  simp only [body,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_cell,coeff_shift_one]

omit [CharZero K] [IsAlgClosed K] in
theorem coeff_slope (h : K) (P : K[X]) (i : ℕ) :
    (derivative (special h)*P).coeff i = slope h P i := by
  have he : derivative (special h) = 4*X^3+C (4*h)*X+C (40*(1-h)) := by
    rw [special_eq]
    norm_num [derivative_pow,derivative_mul,map_ofNat]
    ring
  rw [he]
  simp only [slope,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_cell,coeff_shift_one,
    coeff_ofNat_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem second_at (he : ode (special h) D = (C u*X^2+C x*X+C y)*D) (i : ℕ) :
    2*body h (derivative (derivative D)) i + 3*slope h (derivative D) i =
    u*cell D 2 i + x*cell D 1 i + y*D.coeff i := by
  have ht := congrArg (fun p => coeff p i) he
  simpa only [ode,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_ofNat_mul,coeff_body,
    coeff_slope,coeff_cell,coeff_shift_one] using ht

omit [CharZero K] [IsAlgClosed K] in
theorem first_at (he : equation (special h) R = C c) (i : ℕ) :
    7*slope h R i - 2*body h (derivative R) i = if i = 0 then c else 0 := by
  have ht := congrArg (fun p => coeff p i) he
  simpa only [equation,mul_assoc,coeff_sub,coeff_ofNat_mul,coeff_body,coeff_slope,coeff_C]
    using ht

omit [CharZero K] [IsAlgClosed K] in
theorem prod_at (hd : D.natDegree = 6) (he : R = D*F) (i : ℕ) :
    R.coeff i = D.coeff 0*F.coeff i+D.coeff 1*cell F 1 i+D.coeff 2*cell F 2 i+
      D.coeff 3*cell F 3 i+D.coeff 4*cell F 4 i+D.coeff 5*cell F 5 i+D.coeff 6*cell F 6 i := by
  rw [he]
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow,hd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,add_mul,
    mul_assoc,coeff_add,coeff_C_mul,coeff_cell]

omit [IsAlgClosed K] [CharZero K] in
theorem quotient {s t : K} (g : Normal h D R F s t) (hs : s ≠ 0) :
    ∃ x y : K, ode (special h) D = (C 132*X^2+C x*X+C y)*D := by
  obtain ⟨u,v,w,he⟩ := small_quotient g.dd (by rw [special_eq]; compute_degree!) g.second
  have h₇ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 7 by rw [g.dd]; decide)
  have h₈ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 8 by rw [g.dd]; decide)
  have h₉ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 9 by rw [g.dd]; decide)
  have h₁₀ := coeff_eq_zero_of_natDegree_lt (show D.natDegree < 10 by rw [g.dd]; decide)
  have hu := second_at he 8
  norm_num [body,slope,cell,coeff_derivative,h₇,h₈,h₉,h₁₀,g.ld] at hu
  have hv : u = 132 := by
    apply mul_right_cancel₀ hs
    linear_combination -hu
  exact ⟨v,w,hv ▸ he⟩

end J2.ThreeEightyFour.Twelve
