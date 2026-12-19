module

public import J2.ThreeEightyFour.QuinticSpacing
public import J2.Coefficients.Odd
import J2.Quintic.Shift

/-! # The bracket at the first odd row -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {p r s t u v L : K[X]}

def shifted (d : ℕ) (p : K[X]) := X*derivative p - (d : K[X])*p

def variation (n : ℕ) (f G p q : K[X]) :=
  shifted 15 f*((6-n:K[X])*q) + shifted 15 p*(6*G) -
    (5*f*shifted 18 q + ((5-n:K[X])*p)*shifted 18 G)

def depth (b n : ℕ) := (n+8*(b+1)+2)/3

structure Profile (f G t u : K[X]) : Prop where
  df : f.natDegree ≤ 12
  dg : G.natDegree ≤ 15
  dt : t.natDegree ≤ 3
  du : u.natDegree ≤ 6
  f0 : f.coeff 0 = 1
  g0 : G.coeff 0 = 1
  t0 : t.coeff 0 = 1
  u0 : u.coeff 0 = 1
  fs : ∀ i, ¬ 3 ∣ i → f.coeff i = 0
  gs : ∀ i, ¬ 3 ∣ i → G.coeff i = 0
  ts : ∀ i, ¬ 3 ∣ i → t.coeff i = 0
  us : ∀ i, ¬ 3 ∣ i → u.coeff i = 0
  pair : GD.Agree 27 (G^5) (f^6)
  first : GD.Agree 6 (t^5) f
  second : GD.Agree 8 (u^5) (f^2)
  live : f ≠ 1 ∨ G ≠ 1 ∨ t ≠ 1 ∨ u ≠ 1

def Range (d n : ℕ) (p : K[X]) : Prop :=
  ∀ i, p.coeff i ≠ 0 → n ≤ 3*i ∧ 2*i ≤ 5*d+n ∧ i ≤ 3*d

structure Layer (n : ℕ) (f G t u p q r s : K[X]) : Prop where
  sp : Range 5 n p
  sq : Range 6 n q
  dr : r.natDegree ≤ 3
  ds : s.natDegree ≤ 6
  cleanP : n = 5 → p.coeff 15 = 0
  cleanQ : n = 1 → q.coeff 3 = 0
  jac : variation n f G p q = 0
  first : GD.Agree (depth 1 n) p (5*t^4*r)
  second : GD.Agree (depth 2 n) (2*f*p) (5*u^4*s)
  live : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0

theorem shift_coeff (P : Plane K) (d i : ℕ) :
    coeffX (dy P-(d : Plane K)*P) i = shifted d (coeffX P i) := by
  have hy (Q : Plane K) : coeffX (y K*Q) i = X*coeffX Q i := by
    simpa only [vertical_X] using coeffX_vertical_mul X Q i
  rw [coeffX_sub,coeffX_nat,dy,hy,coeffX_dy,shifted]

theorem shift_gap (hp : OddGap P n) (d : ℕ) : OddGap (dy P-(d : Plane K)*P) n := by
  intro i hi ho
  rw [shift_coeff,hp _ hi ho,shifted,map_zero,mul_zero,mul_zero,sub_self]

theorem Board.variation_zero (h : Board P Q J) (hp : OddGap P n) (hq : OddGap Q n)
    (ho : n%2 = 1) :
    variation n (border P) (border Q) (coeffX P n) (coeffX Q n) = 0 := by
  have hz := congrArg (fun R => coeffX R n) h.eqn
  have hr : Bound (axis 0) (MvPolynomial.C J*y K^27) 0 :=
    ((bound_C _ _).mul ((bound_y (K := K) _).pow 27)).mono (by decide)
  have hb (d : ℕ) (R : Plane K) :
      border (dy R-(d : Plane K)*R) = shifted d (border R) := by
    simpa using shift_coeff R d 0
  have ha (d : ℤ) (R : Plane K) : border (radial d R) = d*border R := by
    simpa using coeffX_radial d 0 R
  dsimp only [bracket] at hz
  have h₅ : (3:Plane K)*(↑(5:ℕ)) = ↑(15:ℕ) := by norm_num
  have h₆ : (3:Plane K)*(↑(6:ℕ)) = ↑(18:ℕ) := by norm_num
  rw [h₅,h₆] at hz
  rw [coeffX_sub,(shift_gap hp 15).project (hq.radial ↑(6:ℕ)) ho,
    (hp.radial ↑(5:ℕ)).project (shift_gap hq 18) ho,hb,hb,ha,ha,
    shift_coeff,shift_coeff,coeffX_radial,coeffX_radial,hr.coeffX_zero (by omega)] at hz
  simpa only [variation,Int.cast_natCast,Nat.cast_ofNat,Int.cast_ofNat] using hz

end J2.ThreeEightyFour.Quintic
