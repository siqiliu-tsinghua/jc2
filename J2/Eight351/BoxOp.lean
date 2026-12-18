module

public import J2.Eightfold.MotherRows

/-! # Coefficient recurrence for the equality case in the square bound -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Box
open Eightfold.Mother

variable {K : Type*} [Field K] {R F M H S f : K[X]} {a b d c : K}

def depressed (a b : K) : K[X] := X^3+C a*X+C b

def op (a b d : K) (R : K[X]) :=
  clockOp (depressed a b) ((depressed a b)^2+C d) R

theorem expand_op (a b d : K) (R : K[X]) :
    op a b d R =
    C (33)*(X^8*R)+
      C (77*a)*(X^6*R)+
      C (66*b)*(X^5*R)+
      C (55*a^2)*(X^4*R)+
      C (88*a*b)*(X^3*R)+
      C (11*a^3+33*b^2+39*d)*(X^2*R)+
      C (22*a^2*b)*(X^1*R)+
      C (11*a*b^2+13*a*d)*R -
    3*((X^9*derivative R)+
      C (3*a)*(X^7*derivative R)+
      C (3*b)*(X^6*derivative R)+
      C (3*a^2)*(X^5*derivative R)+
      C (6*a*b)*(X^4*derivative R)+
      C (a^3+3*b^2+d)*(X^3*derivative R)+
      C (3*a^2*b)*(X^2*derivative R)+
      C (3*a*b^2+a*d)*(X^1*derivative R)+
      C (b^3+b*d)*derivative R) := by
  simp only [op,clockOp,depressed,map_add,derivative_pow,derivative_X,
    derivative_C,derivative_mul,map_mul,map_ofNat,map_pow]
  norm_num [map_ofNat]
  ring

theorem row (he : op a b d R = C c) (n : ℕ) :
    33*shifted R n 8+
      77*a*shifted R n 6+
      66*b*shifted R n 5+
      55*a^2*shifted R n 4+
      88*a*b*shifted R n 3+
      (11*a^3+33*b^2+39*d)*shifted R n 2+
      22*a^2*b*shifted R n 1+
      (11*a*b^2+13*a*d)*R.coeff n -
    3*(shifted (derivative R) n 9+
      3*a*shifted (derivative R) n 7+
      3*b*shifted (derivative R) n 6+
      3*a^2*shifted (derivative R) n 5+
      6*a*b*shifted (derivative R) n 4+
      (a^3+3*b^2+d)*shifted (derivative R) n 3+
      3*a^2*b*shifted (derivative R) n 2+
      (3*a*b^2+a*d)*shifted (derivative R) n 1+
      (b^3+b*d)*(derivative R).coeff n) = if n = 0 then c else 0 := by
  rw [expand_op] at he
  simpa only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,shifted]
    using congrArg (fun p => coeff p n) he

end Box

end J2.Eight351
