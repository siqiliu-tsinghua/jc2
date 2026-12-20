module

public import J2.TriplePair392.Expand

/-! # The determinant for a pair of homogeneous terms -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α γ : K} {e i j k l m n r : ℕ}

open Twisted
variable {s t' : Site} {p q : Row K}

open Polynomial in
private theorem weight_power (f : Polynomial K) (m : ℕ) :
    f * derivative (f^m) = (m:Polynomial K)*f^m*derivative f := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ,pow_succ]
    simp only [map_add,map_natCast,map_one,Nat.cast_succ]
    ring

open Polynomial in
theorem deriv_W {j : ℤ} (h : Fits m j) :
    quad K * derivative (W K m j) = ((m:Polynomial K)*Polynomial.X - (j:Polynomial K))*W K m j := by
  have ha := weight_power (Polynomial.X+(1:Polynomial K)) (east m j)
  have hb := weight_power (Polynomial.X-(1:Polynomial K)) (west m j)
  simp only [map_add,map_sub,derivative_X,derivative_one,add_zero,sub_zero,mul_one] at ha hb
  have hi : (m:Polynomial K) = east m j + (west m j:Polynomial K) := by
    rw [← Nat.cast_add,h.1]
  have hj : (j:Polynomial K) = (east m j:Polynomial K) - west m j := by
    simpa only [Int.cast_sub,Int.cast_natCast] using
      congrArg (fun t : ℤ => (t:Polynomial K)) h.2.symm
  rw [W,star,derivative_mul,hi,hj,quad]
  linear_combination (Polynomial.X-1)*(Polynomial.X-1)^west m j*ha + (Polynomial.X+1)*(Polynomial.X+1)^east m j*hb

theorem term_x (e : ℕ) (p : Row K) (s : Site) :
    x K*pderiv 0 (term e p s) = (s.1:Plane K)*term e p s := by
  have he (n : ℕ) : x K*pderiv 0 (x K^n) = (n:Plane K)*x K^n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [pderiv_pow,Nat.add_sub_cancel,pow_succ]
      simp only [x,pderiv_X_self]
      ring
  rw [term,pderiv_mul,vertical_dx]
  linear_combination vertical (Polynomial.C (p s.1 s.2)*W K (e*4+s.1) s.2) * he s.1

theorem term_y (p : Row K) (hs : s ∈ sites e) :
    vertical (quad K)*pderiv 1 (term e p s) =
      (((e*4+s.1:ℕ):Plane K)*y K - (s.2:Plane K))*term e p s := by
  have he := congrArg (vertical (K := K)) (deriv_W (fits_site hs))
  simp only [map_mul,map_sub,map_natCast,map_intCast,vertical_X] at he
  rw [← map_sub,← show quad K = Polynomial.X^2-1 from rfl] at he
  have hx : pderiv 1 (x K^s.1) = 0 := by simp [x]
  rw [term,pderiv_mul,hx,vertical_dy,Polynomial.derivative_C_mul]
  simp only [map_mul,vertical_C]
  linear_combination x K^s.1 * C (p s.1 s.2)*he

theorem op_term (p q : Row K) (hs : s ∈ grid10) (ht : t' ∈ grid14) :
    x K * op (term 5 p s) (term 7 q t') =
      C (det (s,t'):K) * term 5 p s * term 7 q t' := by
  rw [← sites5] at hs
  rw [← sites7] at ht
  let P := term 5 p s
  let Q := term 7 q t'
  let F := vertical (quad K)
  calc
    x K * op P Q =
        2*y K*(14*(x K*pderiv 0 P)*Q - 10*P*(x K*pderiv 0 Q)) -
        ((x K*pderiv 0 P)*(F*pderiv 1 Q) - (F*pderiv 1 P)*(x K*pderiv 0 Q)) := by
      unfold op jac F
      ring
    _ = _ := by
      unfold P Q F
      rw [term_x,term_x,term_y p hs,term_y q ht]
      simp only [det,map_intCast]
      push_cast
      ring

theorem Fits.join {j k : ℤ} (h : Fits m j) (g : Fits n k) :
    east (m+n) (j+k) = east m j + east n k ∧ west (m+n) (j+k) = west m j + west n k := by
  unfold Fits east west at *
  omega

theorem Fits.add {j k : ℤ} (h : Fits m j) (g : Fits n k) : Fits (m+n) (j+k) := by
  obtain ⟨he,hw⟩ := h.join g
  unfold Fits at *
  omega

theorem W_mul {j k : ℤ} (h : Fits m j) (g : Fits n k) :
    W K m j * W K n k = W K (m+n) (j+k) := by
  rw [W,W,W,star_mul,(h.join g).1,(h.join g).2]

theorem op_cell (p q : Row K) (hs : s ∈ grid10) (ht : t' ∈ grid14) :
    x K * op (term 5 p s) (term 7 q t') =
      x K^(s.1+t'.1) * vertical (Polynomial.C (pay p q (s,t'))*
        W K (48+(s.1+t'.1)) (s.2+t'.2)) := by
  rw [op_term p q hs ht]
  rw [← sites5] at hs
  rw [← sites7] at ht
  rw [show 48+(s.1+t'.1) = 5*4+s.1+(7*4+t'.1) by omega,← W_mul (fits_site hs) (fits_site ht)]
  simp only [term,pay,map_mul,vertical_C,pow_add]
  ring

end J2.TriplePair392
