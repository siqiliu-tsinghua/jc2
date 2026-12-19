module

public import J2.TwoRoots.Bracket
public import J2.Coefficients.Cone

/-! # Products and brackets at the first odd row -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m n : ℕ}

/-- Odd rows strictly below the indicated index vanish. -/
def OddGap (P : Plane K) (n : ℕ) : Prop :=
  ∀ i, i < n → i % 2 = 1 → coeffX P i = 0

theorem coeffX_scale (u : K) (P : Plane K) (i : ℕ) :
    coeffX (MvPolynomial.C u*P) i = C u*coeffX P i := by
  ext j
  rw [coeffX_coeff,coeff_C_mul,coeffX_coeff,entry_scale]

namespace OddGap

theorem before (h : OddGap P n) (hm : m ≤ n) : OddGap P m :=
  fun i hi => h i (hi.trans_le hm)

theorem project (hp : OddGap P n) (hq : OddGap Q n) (hn : n % 2 = 1) :
    coeffX (P*Q) n = border P*coeffX Q n+coeffX P n*border Q := by
  cases n with
  | zero => omega
  | succ n =>
    rw [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_succ',coeffX_zero,Nat.sub_zero,
      Nat.sub_self,coeffX_zero,Finset.sum_eq_zero,zero_add]
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases h : (k+1)%2 = 1
    · rw [hp _ (by omega) h,zero_mul]
    rw [hq _ (by omega) (by omega),mul_zero]

theorem mul (hp : OddGap P n) (hq : OddGap Q n) : OddGap (P*Q) n := by
  intro i hi he
  rw [(hp.before hi.le).project (hq.before hi.le) he,hp i hi he,hq i hi he,mul_zero,zero_mul,
    add_zero]

theorem pow (hp : OddGap P n) (m : ℕ) : OddGap (P^m) n := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact fun i _ hi => (show Bound (axis 0) (1 : Plane K) 0 by simpa using bound_C (axis 0) (1:K)).coeffX_zero (by omega)
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul hp

theorem power (hp : OddGap P n) (hn : n % 2 = 1) (m : ℕ) :
    coeffX (P^m) n = m * border P^(m-1)*coeffX P n := by
  induction m with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul]
    exact (show Bound (axis 0) (1 : Plane K) 0 by simpa using bound_C (axis 0) (1:K)).coeffX_zero (by omega)
  | succ m ih =>
    rw [pow_succ,(hp.pow m).project hp hn,ih,map_pow,Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem radial (hp : OddGap P n) (E : ℤ) : OddGap (J2.radial E P) n := by
  intro i hi he
  rw [coeffX_radial,hp i hi he,mul_zero]

theorem derivative (hp : OddGap P n) : OddGap (MvPolynomial.pderiv 1 P) n := by
  intro i hi he
  rw [coeffX_dy,hp i hi he,map_zero]

theorem jac (hp : OddGap P n) (hq : OddGap Q n) (hn : n%2 = 1) (E F : ℤ) :
    coeffX (localJac E F P Q) n =
      (E:K[X])*border P*Polynomial.derivative (coeffX Q n) +
      (E-n:K[X])*coeffX P n*Polynomial.derivative (border Q) -
      (Polynomial.derivative (border P)*((F-n:K[X])*coeffX Q n) +
        Polynomial.derivative (coeffX P n)*(F*border Q)) := by
  rw [localJac,coeffX_sub,(hp.radial E).project hq.derivative hn,
    hp.derivative.project (hq.radial F) hn]
  have hr (D : ℤ) (R : Plane K) : border (J2.radial D R) = D*border R := by
    simpa using coeffX_radial D 0 R
  have hy (R : Plane K) : border (MvPolynomial.pderiv 1 R) = Polynomial.derivative (border R) := by
    simpa using coeffX_dy R 0
  rw [hr,hr,hy,hy,coeffX_radial,coeffX_radial,coeffX_dy,coeffX_dy]

end OddGap
end J2
