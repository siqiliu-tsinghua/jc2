module

public import J2.Seven348.Triple.Expressions

/-! # Differentiating the clock and the polynomial representative of the potential -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {x t v : K}

def slope (x : K) : K[X] := 3*X+C x

theorem slope_value (p : Window z (cubic x t u) ε g h) :
    (slope x).eval z = g*ε := by
  rw [← p.slope]
  simp only [slope,cubic,taylor_apply,add_comp,pow_comp,X_comp,C_comp,mul_comp,coeff_add,
    coeff_C_mul,coeff_X_add_C_pow,coeff_C,eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  norm_num [Nat.choose,coeff_X]
  ring

theorem mother_derivatives (p : Window z (cubic x t u) ε g h) (v : K) :
    (derivative (cubic x t u+square v)).eval z = ε+2*z ∧
    (taylor z (cubic x t u+square v)).coeff 2 = (slope x).eval z+1 := by
  rw [map_add,eval_add,p.simple,map_add,coeff_add,p.slope,slope_value p,square]
  norm_num [derivative_pow,map_ofNat,taylor_apply,add_comp,pow_comp,X_comp,C_comp,
    coeff_X_add_C_pow,Nat.choose]

def auxiliary (T V : K[X]) := (derivative T*V^5-1) /ₘ T

theorem clock_derivative (p : Window z (cubic x t u) ε g h)
    (hd : cubic x t u ∣ derivative (cubic x t u)*square v^5-1) :
    2*(slope x).eval z*((square v).eval z)^5+10*ε*z*((square v).eval z)^4 =
      ε*(auxiliary (cubic x t u) (square v)).eval z := by
  have hr : derivative (cubic x t u)*square v^5-1 =
      cubic x t u*auxiliary (cubic x t u) (square v) := by
    have ht := modByMonic_add_div (derivative (cubic x t u)*square v^5-1) (cubic x t u)
    rw [(modByMonic_eq_zero_iff_dvd p.cubic).mpr hd,zero_add] at ht
    exact ht.symm
  have hx : (derivative (derivative (cubic x t u))).eval z = 2*(slope x).eval z := by
    rw [← taylor_coeff_one,taylor_der,coeff_derivative,p.slope,slope_value p]
    norm_num; ring
  have hv : (derivative (square v)).eval z = 2*z := by norm_num [square,derivative_pow,map_ofNat]
  have hh := congrArg (fun V : K[X] => (derivative V).eval z) hr
  rw [map_sub,derivative_mul,derivative_pow,derivative_one,derivative_mul] at hh
  norm_num [hx,hv,p.simple,p.root] at hh
  linear_combination hh

theorem potential_jet (p : Window z T ε g h)
    (hu : U = C c*square v^5+T*D) :
    (derivative U).eval z = 10*c*z*((square v).eval z)^4 + ε*D.eval z ∧
    (taylor z U).coeff 2 = (5*((square v).eval z)^4+40*z^2*((square v).eval z)^3)*c+
      g*ε*D.eval z+ε*(derivative D).eval z := by
  have hv : (derivative (square v)).eval z = 2*z := by norm_num [square,derivative_pow,map_ofNat]
  have h₂ : (taylor z (square v)).coeff 2 = 1 := by
    norm_num [square,taylor_apply,add_comp,pow_comp,X_comp,C_comp,coeff_X_add_C_pow,Nat.choose]
  constructor
  · rw [hu,derivative_add,derivative_C_mul,derivative_pow,derivative_mul]
    norm_num [hv,p.root,p.simple]; ring
  rw [hu,map_add,coeff_add,taylor_mul,taylor_C,coeff_C_mul,taylor_pow,taylor_mul,
    prod_two,taylor_coeff_zero,taylor_coeff_one,taylor_coeff_one,taylor_coeff_zero,p.root,
    p.simple,p.slope]
  simp only [pow_succ,pow_zero,one_mul,prod_zero,prod_one,prod_two,taylor_coeff_zero,taylor_coeff_one,
    h₂,hv]
  ring

end J2.Seven348.Triple
