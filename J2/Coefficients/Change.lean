module

public import J2.TwoRoots.Bracket
public import J2.Coefficients.Cone

/-! # Linearization at the first positive row of one coordinate -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m n : ℕ}

/-- Only the border may be nonzero below row n. -/
def RowGap (P : Plane K) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i < n → coeffX P i = 0

namespace RowGap

theorem project (hp : RowGap P n) (hn : 0 < n) (Q : Plane K) :
    coeffX (P*Q) n = border P*coeffX Q n+coeffX P n*border Q := by
  cases n with
  | zero => omega
  | succ n =>
    rw [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_succ',coeffX_zero,Nat.sub_zero,
      Nat.sub_self,coeffX_zero,Finset.sum_eq_zero,zero_add]
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hp _ (by omega) (by omega),zero_mul]

theorem power (hp : RowGap P n) (hn : 0 < n) (m : ℕ) :
    coeffX (P^m) n = m * border P^(m-1)*coeffX P n := by
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul]
    exact (show Bound (axis 0) (1 : Plane K) 0 by simpa using bound_C (axis 0) (1:K)).coeffX_zero (by omega)
  | succ m ih =>
    rw [pow_succ',hp.project hn,ih,map_pow,Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem radial (hp : RowGap P n) (E : ℤ) : RowGap (J2.radial E P) n := by
  intro i hi he
  rw [coeffX_radial,hp i hi he,mul_zero]

theorem derivative (hp : RowGap P n) : RowGap (MvPolynomial.pderiv 1 P) n := by
  intro i hi he
  rw [coeffX_dy,hp i hi he,map_zero]

theorem jac (hp : RowGap P n) (Q : Plane K) (hn : 0 < n) (E F : ℤ) :
    coeffX (localJac E F P Q) n =
      (E:K[X])*border P*Polynomial.derivative (coeffX Q n) +
      (E-n:K[X])*coeffX P n*Polynomial.derivative (border Q) -
      (Polynomial.derivative (border P)*((F-n:K[X])*coeffX Q n) +
        Polynomial.derivative (coeffX P n)*(F*border Q)) := by
  rw [localJac,coeffX_sub,(hp.radial E).project hn,
    hp.derivative.project hn]
  have hr (D : ℤ) (R : Plane K) : border (J2.radial D R) = D*border R := by
    simpa using coeffX_radial D 0 R
  have hy (R : Plane K) : border (MvPolynomial.pderiv 1 R) = Polynomial.derivative (border R) := by
    simpa using coeffX_dy R 0
  rw [hr,hr,hy,hy,coeffX_radial,coeffX_radial,coeffX_dy,coeffX_dy]

end RowGap
end J2
