module

public import J2.Split360.Regularity

/-! # The shifted equation and its three-term coefficient recurrence -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {u v a b c : K} {F G : K[X]} {m n : ℕ}

def quadratic (u v : K) : K[X] := X^2+C u*X+C v

def op (a b c u v : K) (F : K[X]) :=
  C a*X*quadratic u v*derivative F+(C b*quadratic u v-C c*X*derivative (quadratic u v))*F

private theorem expand_op (a b c u v : K) (F : K[X]) :
    op a b c u v F =
      X*(X*(C a*(X*derivative F)+C (b-2*c)*F))+
      X*(C u*(C a*(X*derivative F)+C (b-c)*F))+
      C v*(C a*(X*derivative F)+C b*F) := by
  rw [op,quadratic,map_add,map_add,derivative_mul,derivative_X,derivative_C,
    derivative_C,derivative_pow,derivative_X]
  norm_num
  ring

private theorem euler (F : K[X]) (n : ℕ) :
    (X*derivative F).coeff n = n*F.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ];ring

theorem op_coeff (h : op a b c u v F = G) (n : ℕ) :
    (a*n+b-2*c)*F.coeff n+(a*(n+1)+b-c)*u*F.coeff (n+1)+
      (a*(n+2)+b)*v*F.coeff (n+2)=G.coeff (n+2) := by
  rw [← h,expand_op]
  simp only [coeff_add,coeff_X_mul,coeff_C_mul,euler,coeff_derivative]
  push_cast
  ring

theorem op_zero (h : op a b c u v F = G) :
    b*v*F.coeff 0 = G.coeff 0 := by
  rw [← h,expand_op]
  simp
  ring

theorem op_one (h : op a b c u v F = G) :
    (b-c)*u*F.coeff 0+(a+b)*v*F.coeff 1 = G.coeff 1 := by
  rw [← h,expand_op]
  simp [coeff_derivative]
  ring

theorem op_degree (h : op a b c u v F = G) (hg : G.natDegree ≤ 2)
    (hx : ∀ k : ℕ, m < k → a*k+b-2*c ≠ 0) :
    F.natDegree ≤ m := by
  by_contra! hn
  have hh := op_coeff h F.natDegree
  rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < F.natDegree+1 by omega),
    coeff_eq_zero_of_natDegree_lt (show F.natDegree < F.natDegree+2 by omega),
    coeff_eq_zero_of_natDegree_lt (show G.natDegree < F.natDegree+2 by omega),
    mul_zero,mul_zero,add_zero,add_zero,← leadingCoeff] at hh
  exact mul_ne_zero (hx _ hn) (leadingCoeff_ne_zero.mpr (by
    intro hf; rw [hf,natDegree_zero] at hn;omega)) hh

end J2.Split360
