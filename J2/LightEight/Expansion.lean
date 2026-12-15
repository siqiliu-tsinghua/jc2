module

public import J2.LightEight.Tests

/-! # Four normalized coefficient rows and their multiplication rule -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight

structure Four (K : Type*) [Field K] where
  a : K[X]
  b : K[X]
  c : K[X]
  d : K[X]

namespace Four

def mul (f g : Four K) : Four K :=
  ⟨f.a*g.a,f.a*g.b+f.b*g.a,f.a*g.c+f.b*g.b+f.c*g.a,f.a*g.d+f.b*g.c+f.c*g.b+f.d*g.a⟩

def power (f : Four K) : ℕ → Four K
  | 0 => ⟨1,0,0,0⟩
  | n+1 => (power f n).mul f

def get (f : Four K) : ℕ → K[X]
  | 0 => f.a
  | 1 => f.b
  | 2 => f.c
  | _ => f.d

end Four

/-- Replace the first variable by the square of the span, divide by a
fixed power of the span, and measure each row in units of β. -/
structure Expansion (β : K) (P : Plane K) (j : ℕ) (v : Four K) : Prop where
  zero : coeffX P 0 = span K^j*v.a
  one : span K^2*coeffX P 1 = C β*span K^j*v.b
  two : span K^4*coeffX P 2 = C β^2*span K^j*v.c
  three : span K^6*coeffX P 3 = C β^3*span K^j*v.d

variable {L M : Four K}

namespace Expansion

theorem unit (β : K) : Expansion β 1 0 ⟨1,0,0,0⟩ := by
  have he (i : ℕ) : coeffX (1:Plane K) i = if i = 0 then 1 else 0 := by
    simpa using coeffX_vertical (1:K[X]) i
  constructor <;> rw [he] <;> norm_num

theorem mul (h : Expansion β P j L) (g : Expansion β Q k M) :
    Expansion β (P*Q) (j+k) (L.mul M) := by
  constructor <;>
    norm_num only [Four.mul,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      pow_add,Nat.reduceSub]
  · rw [h.zero,g.zero]
    ring
  · rw [mul_add,mul_left_comm (span K^2),← mul_assoc (span K^2) (coeffX P 1),
      h.zero,g.one,h.one,g.zero]
    ring
  · rw [mul_add,mul_add,mul_left_comm (span K^4),
      show span K^4*(coeffX P 1*coeffX Q 1) = (span K^2*coeffX P 1)*(span K^2*coeffX Q 1)
        by ring,← mul_assoc (span K^4) (coeffX P 2),h.zero,g.two,h.one,g.one,h.two,g.zero]
    ring
  · rw [mul_add,mul_add,mul_add,mul_left_comm (span K^6),
      show span K^6*(coeffX P 1*coeffX Q 2) = (span K^2*coeffX P 1)*(span K^4*coeffX Q 2)
        by ring,
      show span K^6*(coeffX P 2*coeffX Q 1) = (span K^4*coeffX P 2)*(span K^2*coeffX Q 1)
        by ring,← mul_assoc (span K^6) (coeffX P 3),h.zero,g.three,h.one,g.two,h.two,g.one,
      h.three,g.zero]
    ring

theorem pow (h : Expansion β P j L) (k : ℕ) : Expansion β (P^k) (k*j) (L.power k) := by
  induction k with
  | zero => rw [pow_zero,zero_mul,Four.power]; exact unit β
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,Four.power]
    exact ih.mul h

end Expansion

end J2.LightEight
