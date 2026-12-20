module

public import J2.FourHundred.FifteenThreeAction

/-! # Truncating a third power to six binomial terms -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- The coefficient of u^n in the expansion of (1+u)^(k/3). -/
def chooseThird (K : Type*) [Field K] (k : ℕ) : ℕ → K
  | 0 => 1
  | n+1 => chooseThird K k n*(k-3*(n:K))/(3*(n+1:K))

def partialThird (k : ℕ) (P : Plane K) : ℕ → Plane K
  | 0 => 1
  | n+1 => partialThird k P n+MvPolynomial.C (chooseThird K k (n+1))*(P-1)^(n+1)

theorem partial_border (k n : ℕ) (h : border P = 1) :
    border (partialThird k P n) = 1 := by
  induction n with
  | zero => simp [partialThird]
  | succ n ih => simp [partialThird,ih,h]

variable [CharZero K]

theorem choose_next (K : Type*) [Field K] [CharZero K] (k n : ℕ) :
    (MvPolynomial.C (chooseThird K k (n+1)):Plane K)*(3*(n+1:Plane K)) =
    MvPolynomial.C (chooseThird K k n)*((k:Plane K)-3*(n:Plane K)) := by
  have h : chooseThird K k (n+1)*(3*(n+1:K)) = chooseThird K k n*(k-3*(n:K)) := by
    rw [chooseThird,div_mul_cancel₀ _ (by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast (Nat.succ_ne_zero n)))]
  simpa only [map_mul,map_add,map_sub,map_natCast,map_ofNat,map_one] using
    congrArg (MvPolynomial.C (σ:=Fin 2)) h

theorem action_partial (P : Plane K) (k n : ℕ) :
    action k P (partialThird k P n) =
      MvPolynomial.C (chooseThird K k n)*(3*(n:Plane K)-(k:Plane K))*(P-1)^n*drift P := by
  induction n with
  | zero => simp [partialThird,action_unit,chooseThird]
  | succ n ih =>
    rw [partialThird,action_add,ih,action_scale,action_power,Nat.cast_succ]
    linear_combination (P-1)^n*drift P * choose_next K k n

omit [CharZero K] in
theorem Mirror.square (h : Mirror P Q J) : x K^2 ∣ P-1 := by
  have ht : x K ∣ P-1 := x_dvd (by simp [h.start])
  apply dvd_succ_of_coeffX (by simpa using ht : x K^1 ∣ P-1)
  rw [coeffX_sub,h.flat]
  have he := coeffX_x_vertical (1:K[X]) 0 1
  simpa using (show coeffX (1:Plane K) 1 = 0 by simpa using he)

theorem Mirror.approx (h : Mirror P Q J) (k : ℕ) :
    x K^14 ∣ action k P (partialThird k P 6) := by
  rw [action_partial,show (14:ℕ) = 2*6+2 by decide,pow_add,pow_mul]
  exact mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h.square 6) _)
    (drift_pad h.square)

end J2.FourHundred.FifteenThree
