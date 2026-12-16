module

public import J2.FiveMixed.Rows
public import J2.GD.Positive.Theta

/-! # The first-correction equation on the progression of exponents 52, 47, …, 2 -/

@[expose] public section
noncomputable section
namespace J2.FiveMixed
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K]
    {P Q R : Plane K} {f L S T A B : K[X]} {J a b w v : K} {i j k m n : ℕ}

/-- The common factors Y and Y^5-b have been removed. -/
def op (a b : K) (A : K[X]) : K[X] :=
  X^10*(208*A-4*GD.radial A)+
  C a*X^5*(4*GD.radial A-143*A)+C b*X^5*(4*GD.radial A-78*A)+
  C (a*b)*(13*A-4*GD.radial A)

def line (A : K[X]) (i : ℕ) := A.coeff (52-5*i)

theorem Mother.theta (h : Mother f L a b) (A : K[X]) :
    GD.theta 13 4 f A = X*((X^5-C b)*op a b A) := by
  rw [theta_eq,h.poly,op,GD.radial,map_mul C]
  simp only [derivative_mul,derivative_X,derivative_pow,derivative_sub,derivative_C]
  norm_num [map_ofNat]
  ring

theorem op_coeff (a b : K) (A : K[X]) (i : ℕ) :
    (op a b A).coeff (i+10) = (208-4*(i:K))*A.coeff i+
      (a*(4*(i+5:K)-143)+b*(4*(i+5:K)-78))*A.coeff (i+5)+
      a*b*(13-4*(i+10:K))*A.coeff (i+10) := by
  simp only [op,coeff_add,coeff_X_pow_mul',mul_assoc (C _),coeff_C_mul,
    ite_eq_left (by omega : 10 ≤ i+10),ite_eq_left (by omega : 5 ≤ i+10),
    Nat.add_sub_cancel,show i+10-5=i+5 by omega,coeff_sub,coeff_ofNat_mul,radial_coeff]
  push_cast
  ring

theorem op_low (a b : K) (A : K[X]) :
    (op a b A).coeff 2 = 5*a*b*A.coeff 2 ∧
    (op a b A).coeff 7 = -5*(27*a+14*b)*A.coeff 2-15*a*b*A.coeff 7 := by
  norm_num [op,coeff_add,coeff_X_pow_mul',mul_assoc (C _),coeff_C_mul,coeff_sub,
    coeff_ofNat_mul,radial_coeff]
  constructor <;> ring

variable [CharZero K]

theorem rows (ha : A.natDegree ≤ 52) (hb : (op a b A).natDegree ≤ 7) :
    Rows 4 13 26 a b (line A) := by
  have hh (j : ℕ) := (op_coeff a b A j).symm.trans (coeff_eq_zero_of_natDegree_lt
    (show (op a b A).natDegree < j+10 by omega))
  constructor
  · have he := hh 47
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < 47+10 by omega)] at he
    norm_num [line] at he ⊢
    linear_combination he/5
  intro i hi
  let j := 42-5*i
  have he := hh j
  have hv : (j:K)+5*i=42 := by exact_mod_cast (show j+5*i=42 by unfold j; omega)
  rw [show (j:K) = 42-5*i by linear_combination hv] at he
  rw [line,line,line,show 52-5*(i+2) = j by unfold j; omega,
    show 52-5*(i+1) = j+5 by unfold j; omega,show 52-5*i = j+10 by unfold j; omega]
  push_cast at he ⊢
  linear_combination he/5

end J2.FiveMixed
