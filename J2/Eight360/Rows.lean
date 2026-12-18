module

public import J2.Eight360.Obstruction

/-! # Triangular coefficient comparison at the two reduced heavy sites -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial
open scoped Classical

namespace Small
open Eightfold.Mother TripleClock
variable {K : Type*} [Field K] {M R : K[X]} {k l a b t d : K}

def poly (a b : K) : K[X] := C b*X^2 + C a*X + 1

theorem expand (a b : K) (M : K[X]) :
    clockOp (X*(X-1)) M (poly a b) =
      C (20*b)*(X^3*M) + C (23*a-7*b)*(X^2*M) + C (26-10*a)*(X^1*M) - 13*M -
      C b*(X^4*derivative M) + C (b-a)*(X^3*derivative M) +
      C (a-1)*(X^2*derivative M) + X^1*derivative M := by
  simp only [clockOp,poly,map_add,map_sub,derivative_pow,derivative_one,derivative_X,derivative_C,
    derivative_mul,map_mul,map_one,map_ofNat]
  norm_num [map_ofNat]
  ring

theorem row (he : clockOp (X*(X-1)) M (poly a b) = C d) (n : ℕ) (hn : n ≠ 0) :
    20*b*shifted M n 3 + (23*a-7*b)*shifted M n 2 + (26-10*a)*shifted M n 1 -
    13*M.coeff n - b*shifted (derivative M) n 4 + (b-a)*shifted (derivative M) n 3 +
    (a-1)*shifted (derivative M) n 2 + shifted (derivative M) n 1 = 0 := by
  rw [expand] at he
  simpa only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
    ite_eq_right hn,shifted] using congrArg (fun p => coeff p n) he

variable [CharP K 17]

theorem first (h : avoid t) (hm : M.natDegree = 6) (h₀ : M.eval 0 = 1)
    (he : clockOp (X*(X-1)) M (poly (t-1) 0) = C d) : False := by
  have hZ : M.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h₀]
  have h₇ : M.coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 : M.coeff 1 = 2*t + 3 := by
    have hv := row he 1 (by decide)
    norm_num [shifted,coeff_derivative,hZ] at hv
    grind only
  have h2 : M.coeff 2 = 3*t^2 - 5*t + 1 := by
    have hv := row he 2 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1] at hv
    grind only
  have h3 : M.coeff 3 = t^3 + t^2 - t := by
    have hv := row he 3 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1,h2] at hv
    grind only
  have h4 : M.coeff 4 = 3*t^4 + 2*t^3 - 7*t^2 + 5*t - 8 := by
    have hv := row he 4 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1,h2,h3] at hv
    grind only
  have h5 : M.coeff 5 = 2*t^5 + 3*t^4 + 8*t^3 + 5*t^2 - 8*t + 6 := by
    have hv := row he 5 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1,h2,h3,h4] at hv
    grind only
  have h6 : M.coeff 6 = t^6 - 6*t^5 - 7*t^4 - 8*t^3 + t^2 + 6*t - 7 := by
    have hv := row he 6 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1,h2,h3,h4,h5] at hv
    grind only
  apply short h
  have hv := row he 7 (by decide)
  norm_num [shifted,coeff_derivative,h4,h5,h6,h₇] at hv
  grind only

theorem second (h : avoid t) (hm : M.natDegree = 3) (h₀ : M.eval 0 = 1)
    (he : clockOp (X*(X-1)) M (poly a (t-1-a)) = C d) : False := by
  have hZ : M.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h₀]
  have h₄ : M.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₅ : M.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 : M.coeff 1 = 2*a+5 := by
    have hv := row he 1 (by decide)
    norm_num [shifted,coeff_derivative,hZ] at hv
    grind only
  have h2 : M.coeff 2 = 3*a^2-3*a+4*t-5 := by
    have hv := row he 2 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1] at hv
    grind only
  have h3 : M.coeff 3 = a^3+5*a^2-a*t-7*a-5*t+6 := by
    have hv := row he 3 (by decide)
    norm_num [shifted,coeff_derivative,hZ,h1,h2] at hv
    grind only
  apply long (a := a) h
  · have hv := row he 4 (by decide)
    norm_num [shifted,coeff_derivative,h1,h2,h3,h₄] at hv
    grind only
  have hv := row he 5 (by decide)
  norm_num [shifted,coeff_derivative,h2,h3,h₄,h₅] at hv
  grind only

end Small

end J2.Eight360
