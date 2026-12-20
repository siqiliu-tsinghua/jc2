module

public import J2.FourHundred.FifteenThreeReverse
public import J2.Twin.Rows
public import J2.Quintic.Shift
import J2.Check.Local

/-! # The linear operator on the reversed second polynomial -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem action_add (k : ℕ) (P Q R : Plane K) :
    action k P (Q+R) = action k P Q+action k P R := by
  simp only [action,drift,xx,yy,map_add]
  ring

theorem action_sub (k : ℕ) (P Q R : Plane K) :
    action k P (Q-R) = action k P Q-action k P R := by
  simp only [action,drift,xx,yy,map_sub]
  ring

theorem action_scale (k : ℕ) (P Q : Plane K) (a : K) :
    action k P (MvPolynomial.C a*Q) = MvPolynomial.C a*action k P Q := by
  simp only [action,drift,xx,yy,MvPolynomial.pderiv_C_mul]
  ring

theorem action_step (P Q : Plane K) (k : ℕ) :
    action (k+1) P (x K^2*y K*Q) = x K^2*y K*action k P Q := by
  simp [action,drift,xx,yy,x,y]
  ring

theorem action_shift (P Q : Plane K) (k i : ℕ) :
    action (k+i) P (x K^(2*i)*(y K^i*Q)) = x K^(2*i)*(y K^i*action k P Q) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht (T : Plane K) : x K^(2*(i+1))*(y K^(i+1)*T) =
        x K^2*y K*(x K^(2*i)*(y K^i*T)) := by
      rw [mul_add,mul_one,pow_add,pow_succ]
      ring
    rw [ht,ht,← Nat.add_assoc,action_step,ih]

theorem action_unit (P : Plane K) (k : ℕ) :
    action k P 1 = -(k:Plane K)*drift P := by
  simp [action,drift,xx,yy]

theorem action_power (P : Plane K) (k n : ℕ) :
    action k P ((P-1)^(n+1)) =
      (3*(n+1:Plane K)*(P-1)^n+(3*(n+1:Plane K)-k)*(P-1)^(n+1))*drift P := by
  simp only [action,drift,xx,yy,MvPolynomial.pderiv_pow,map_sub,
    MvPolynomial.pderiv_one,Nat.add_sub_cancel,Nat.cast_succ]
  rw [pow_succ]
  ring

theorem drift_pad (h : x K^n ∣ P-1) : x K^n ∣ drift P := by
  obtain ⟨U,hu⟩ := h
  rw [sub_eq_iff_eq_add.mp hu,drift,xx,yy,map_add,map_add,
    MvPolynomial.pderiv_one,MvPolynomial.pderiv_one,add_zero,add_zero,
    MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,
    show MvPolynomial.pderiv 1 (x K^n) = 0 by simp [x]]
  use drift U - n*U
  have he : x K*MvPolynomial.pderiv 0 (x K^n) = n*x K^n := by
    rw [scaled_diff_pow]
    simp [x]
  unfold drift xx yy
  linear_combination -U*he

theorem coeff_xx (P : Plane K) (n : ℕ) : coeffX (xx P) n = n*coeffX P n := by
  ext i
  rw [coeffX_coeff,xx,Check.entry_euler,idx_left,← C_eq_natCast,coeff_C_mul,coeffX_coeff]

theorem coeff_yy (P : Plane K) (n : ℕ) : coeffX (yy P) n = X*derivative (coeffX P n) := by
  rw [yy,← vertical_X,coeffX_vertical_mul,coeffX_dy]

theorem coeff_drift (P : Plane K) (n : ℕ) :
    coeffX (drift P) n = 2*(X*derivative (coeffX P n))-(n:K[X])*coeffX P n := by
  rw [drift,coeffX_sub,← Nat.cast_ofNat (R:=Plane K) (n:=2),coeffX_nat,coeff_xx,coeff_yy]
  norm_num

end J2.FourHundred.FifteenThree
