module

public import J2.OneFiftySix.Center

/-! # The Gelfand–Dickey positive part of the centered sextic

The polynomials below are A, twice its positive three-halves power
and the five remaining terms of the angular Jacobian. The low defect
and the leading coefficient determine the positive part by theta_unique.
-/

@[expose] public section
noncomputable section
namespace J2.OneFiftySix
open Polynomial GD

variable {K : Type*} [Field K] {A B : Polynomial K}

def sextic (a b u v h : K) :=
  X^6 + C (2*a)*X^4 + C (2*b)*X^3 + C (a^2+2*u)*X^2 +
    C (2*a*b+2*v)*X + C (b^2+2*h+2*a*u)

def twice (a b u v h : K) :=
  C 2*X^9 + C (6*a)*X^7 + C (6*b)*X^6 + C (6*(a^2+u))*X^5 +
    C (6*(2*a*b+v))*X^4 + C (2*(a^3+6*a*u+3*b^2+3*h))*X^3 +
    C (6*(a^2*b+a*v+b*u))*X^2 + C (3*(2*a^2*u+2*a*b^2+2*a*h+2*b*v+u^2))*X +
    C (2*(3*a*b*u+b^3+3*b*h+3*u*v))

def gap4 (a u v h : K) := a*u^2+2*h*u+v^2
def gap3 (b u v h : K) := b*u^2-2*h*v
def gap2 (a b u v h : K) := -7*a^2*u^2-14*a*h*u-a*v^2+12*b*u*v-6*h^2+2*u^3
def gap1 (a b u v h : K) := 5*a*b*u^2-6*a*h*v+4*b*h*u+2*b*v^2+13*u^2*v
def gap0 (a b u v h : K) := 4*a^3*u^2+8*a^2*h*u-8*a*b*u*v+4*a*h^2+
  2*a*u^3+b^2*u^2-2*b*h*v+2*h*u^2-6*u*v^2

def defect (a b u v h : K) :=
  C (60*gap4 a u v h)*X^4+C (-66*gap3 b u v h)*X^3+
    C (-12*gap2 a b u v h)*X^2+C (-6*gap1 a b u v h)*X^1+
    C (6*gap0 a b u v h)*X^0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem defect_eq (a b u v h : K) :
    2*sextic a b u v h * derivative (twice a b u v h) -
      3*derivative (sextic a b u v h)*twice a b u v h = defect a b u v h := by
  simp only [sextic,twice,derivative_add,derivative_C_mul,derivative_X,derivative_X_pow,
    derivative_C,defect,gap4,gap3,gap2,gap1,gap0]
  simp only [map_add,map_mul,map_pow,map_neg,map_sub,map_ofNat,map_natCast]
  ring

theorem defect_degree (a b u v h : K) : (defect a b u v h).natDegree ≤ 4 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [defect,coeff_add,coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

variable [CharZero K]

theorem Head.sextic_form (hh : Head A B) : ∃ a b u v h : K, A = sextic a b u v h := by
  let a := A.coeff 4/2
  let b := A.coeff 3/2
  let u := (A.coeff 2-a^2)/2
  let v := (A.coeff 1-2*a*b)/2
  let h := (A.coeff 0-b^2-2*a*u)/2
  refine ⟨a,b,u,v,h,?_⟩
  have he := A.as_sum_range_C_mul_X_pow
  have h₆ : A.coeff 6 = 1 := hh.da ▸ hh.ma.coeff_natDegree
  rw [hh.da] at he
  norm_num [Finset.sum_range_succ,h₆,hh.centered] at he
  rw [sextic,show 2*a*b+2*v = A.coeff 1 by unfold v; ring,
    show b^2+2*h+2*a*u = A.coeff 0 by unfold h; ring,
    show 2*a = A.coeff 4 by unfold a; ring,show 2*b = A.coeff 3 by unfold b; ring,
    show a^2+2*u = A.coeff 2 by unfold u; ring]
  linear_combination he

theorem Head.positive {a b u v h : K} (hh : Head A B) (ha : A = sextic a b u v h) :
    2*B = twice a b u v h := by
  obtain ⟨J,hJ,hj⟩ := hh.jac
  have hd := defect_eq a b u v h
  rw [← ha] at hd
  apply theta_unique (m := 3) (n := 2) (D := 9) (f := A) (by decide) (by rw [hh.da])
  · have ht : theta 3 2 A (2*B) = X*C (-2*J) := by
      rw [theta_eq,derivative_mul,derivative_ofNat,map_mul,map_neg,map_ofNat]
      norm_num
      linear_combination -2*X*hj
    rw [ht,hh.da]
    exact lt_of_le_of_lt (natDegree_mul_le) (by rw [natDegree_X,natDegree_C]; decide)
  · have ht : theta 3 2 A (twice a b u v h) = - (X*defect a b u v h) := by
      rw [theta_eq]
      norm_num
      linear_combination -X*hd
    rw [ht,natDegree_neg,hh.da]
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_X]; have := defect_degree a b u v h; omega)
  · have h₉ : B.coeff 9 = 1 := hh.db ▸ hh.mb.coeff_natDegree
    rw [coeff_ofNat_mul,h₉]
    simp only [twice,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
    norm_num

end J2.OneFiftySix
