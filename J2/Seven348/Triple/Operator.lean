module

public import J2.Seven348.Triple.Potential

/-! # Taylor coefficients of the reduced two-factor differential operator -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {F G L : K[X]} {m ρ τ : K}

theorem prod_zero (F G : K[X]) : (F*G).coeff 0 = F.coeff 0*G.coeff 0 := by simp

theorem prod_one (F G : K[X]) : (F*G).coeff 1 = F.coeff 0*G.coeff 1+F.coeff 1*G.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i*G.coeff j)]
  simp [Finset.sum_range_succ]

theorem prod_two (F G : K[X]) :
    (F*G).coeff 2 = F.coeff 0*G.coeff 2+F.coeff 1*G.coeff 1+F.coeff 2*G.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i*G.coeff j)]
  simp [Finset.sum_range_succ]

theorem taylor_der (z : K) (F : K[X]) :
    taylor z (derivative F) = derivative (taylor z F) := by
  rw [taylor_apply,taylor_apply,derivative_comp,derivative_add,derivative_C,derivative_X,
    add_zero,one_mul]

theorem Window.cube (h : Window z T ε g k) : (taylor z T).coeff 3 = 1 := by
  rw [← h.degree,coeff_taylor_natDegree,h.cubic.leadingCoeff]

/-- The first two Taylor coefficients of the primitive's differential operator. -/
theorem operator_jets (p : Window z T ε g h)
    (hD : D = 4*GD.twoFactor 2 9 1 T M F)
    (h₁ : (derivative M).eval z = M.eval z*ρ)
    (h₂ : (taylor z M).coeff 2 = M.eval z*τ)
    (hr : ε*F.eval z = c) :
    let f := ε*(derivative F).eval z
    let l := ε*(taylor z F).coeff 2
    velocity D z g 5 = M.eval z*(4*(-7*f-(10*ρ+63*g)*c)) ∧
    bend D z g h 5 10 = M.eval z*(4*(-5*l-(51*g+8*ρ)*f-
      (72*h+69*g*ρ+11*τ+180*g^2)*c)) := by
  have hd := congrArg (taylor z) hD
  rw [GD.twoFactor] at hd
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at hd
  simp only [taylor_mul,map_sub,taylor_der] at hd
  rw [← map_ofNat C (n := 4),← map_ofNat C (n := 2),← map_ofNat C (n := 9),
    taylor_C,taylor_C,taylor_C] at hd
  dsimp only
  unfold velocity bend
  rw [← taylor_coeff_one,← taylor_coeff_zero,hd]
  simp only [coeff_C,one_ne_zero,show (2:ℕ) ≠ 0 by decide,ite_true,ite_false,
    coeff_sub,prod_zero,prod_one,prod_two,coeff_derivative,
    Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,
    taylor_coeff_zero,taylor_coeff_one,p.root,p.simple,p.slope,p.cube,h₁,h₂,mul_zero,zero_mul]
  rw [← hr]
  constructor
  · ring
  linear_combination 108*M.eval z*F.eval z*p.last

theorem fifth_jets (p : Window z T ε g h) (hb : B = C c*M+C b*T)
    (h₁ : (derivative M).eval z = M.eval z*ρ)
    (h₂ : (taylor z M).coeff 2 = M.eval z*τ)
    (hr : b*ε = M.eval z*k) :
    velocity B z g (-3) = M.eval z*(c*(ρ-3*g)+k) ∧
    bend B z g h (-3) 6 = M.eval z*(c*(τ-3*g*ρ-3*h+6*g^2)-2*g*k) := by
  simp only [velocity,bend,hb,map_add,derivative_C_mul,taylor_mul,taylor_C,coeff_add,
    coeff_C_mul,eval_add,eval_mul,eval_C,p.root,p.simple,p.slope,h₁,h₂]
  constructor
  · linear_combination hr
  linear_combination -2*g*hr

end J2.Seven348.Triple
