module

public import J2.Split360.Regular
public import J2.Light.Variance
public import J2.Minors.Moving

/-! # Translation invariants in degrees two and four -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {p q a₀ a₁ a₂ a₃ a₄ : Polynomial K}
    {m n j : ℕ}

def quad {R : Type*} [CommRing R] (a b c : R) := 45*a*c-22*b^2

def fourth {R : Type*} [CommRing R] (a b c d e : R) :=
  10125*a^3*e-9450*a^2*b*d-4725*a^2*c^2+9135*a*b^2*c-2233*b^4

def sqRow (P : Plane K) := quad (slice P 45) (slice P 44) (slice P 43)

def fourthRow (P : Plane K) :=
  fourth (slice P 45) (slice P 44) (slice P 43) (slice P 42) (slice P 41)

private theorem slices (n j : ℕ) (p : ℕ → Plane K) :
    slice (∑ i ∈ Finset.range n, p i) j = ∑ i ∈ Finset.range n, slice (p i) j := by
  simp [slice,stripe,map_sum]

private theorem powers (u : Polynomial K) (n j : ℕ) :
    slice ((y K+along u)^n) j = ↑(n.choose j)*u^(n-j) := by
  rw [add_pow,slices]
  have he (i : ℕ) :
      slice (y K^i*along u^(n-i)*(↑(n.choose i):Plane K)) j =
        if i = j then ↑(n.choose i)*u^(n-i) else 0 := by
    rw [mul_comm _ (↑(n.choose i):Plane K),slice_nat,mul_comm (y K^i),← map_pow,slice_along_term]
    split <;> simp
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),he,ite_eq_left rfl]
    intro b _ hb
    rw [he,ite_eq_right hb]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  exact Finset.sum_eq_zero fun i hi => by rw [he,ite_eq_right
    (by have := Finset.mem_range.mp hi; omega)]

theorem translate (hp : Bound (axis 1) P (↑(45:ℕ))) (u : Polynomial K)
    (he : j+n = 46) :
    slice (translateY u P) j =
      ∑ i ∈ Finset.range n, slice P (j+i)*(↑((j+i).choose i)*u^i) := by
  have h : Low P 46 := hp
  conv_lhs => rw [Trace.expand h,translateY,map_sum,slices]
  rw [← he,Finset.sum_range_add,Finset.sum_eq_zero,zero_add]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [map_mul,map_pow,subst_y,subst_along,slice_along_mul,powers,Nat.add_sub_cancel_left,
      ← Nat.choose_symm (show j ≤ j+i by omega),Nat.add_sub_cancel_left]
  intro i hi
  rw [map_mul,map_pow,subst_y,subst_along,slice_along_mul,powers,
    Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  simp

theorem shifted (hp : Bound (axis 1) P (↑(45:ℕ))) (u : Polynomial K) :
    sqRow (translateY u P) = sqRow P ∧ fourthRow (translateY u P) = fourthRow P := by
  simp only [sqRow,fourthRow,hp.translateY_top u,
    translate hp u (by decide : 44+2 = 46),translate hp u (by decide : 43+3 = 46),
    translate hp u (by decide : 42+4 = 46),translate hp u (by decide : 41+5 = 46)]
  norm_num [Finset.sum_range_succ,quad,fourth,
    show Nat.choose 45 2 = 990 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide,
    show Nat.choose 44 2 = 946 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide,
    show Nat.choose 43 2 = 903 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide,
    show Nat.choose 45 3 = 14190 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide,
    show Nat.choose 44 3 = 13244 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide,
    show Nat.choose 45 4 = 148995 by rw [Nat.choose_eq_factorial_div_factorial (by decide)];decide]
  constructor <;> ring

end J2.Split360
