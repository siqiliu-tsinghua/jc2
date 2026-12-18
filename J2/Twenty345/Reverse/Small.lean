module

public import J2.Twenty345.Reverse.Model

/-! # Each power of the quadratic test costs only half a degree -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Poles Minors Residue
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R B U V : Plane K} {J z w : K} {f A D : K[X]} {T : ℕ → Plane K}
    {i j n k d N : ℕ} {M : ℕ → K[X]} {I H : Fin 3 → ℕ} {c : ℤ}
variable {o : Bud K} {G H' S : Plane K} {v t : K}
open MvPolynomial renaming C → mc

omit [CharZero K] [IsAlgClosed K] in
theorem level_times (hg : Level (dir 2 3) G j) (hh : Level (dir 2 3) H' k) :
    Level (dir 2 3) (G*H') (j+k) := by
  unfold Level
  rw [Nat.cast_add,add_mul]
  exact hg.mul hh

namespace Bud
variable (o : Bud K)
omit [CharZero K] [IsAlgClosed K]

theorem same (t : K) : o.other.Z = o.Z ∧ o.other.quad t = o.quad t := by
  simp [Z,quad,poly,other]

def rest (t : K) : Plane K :=
  mc (2*o.d)*y K+x K*(mc (2*o.e*o.g-t)+mc (o.g^2)*x K^2+
    2*(mc o.e*x K+mc o.g*x K^3)*y K+x K^4*y K^2)

theorem endQ (t : K) : o.endAt (liftAt 2 (o.quad t)) = x K^5*o.rest t := by
  rw [quad,map_sub,show liftAt 2 (o.Z^2) = liftAt 1 o.Z^2 from lift_pow o.levelZ 2,
    map_sub,map_pow,endZ,endPoly,rest]
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
  ring

theorem weight_level (t : K) (j k : ℕ) :
    Level (dir 2 3) (o.Z^j*o.quad t^k) (j+k*2) := by
  have hh : Level (dir 2 3) (o.Z^j) j := by
    simpa using level_pow (b := 2) (a := 3) o.levelZ j
  exact level_times hh (level_pow (b := 2) (a := 3) (o.levelQ t) k)

theorem order (t : K) (j k : ℕ) :
    x K^(5*k) ∣ o.endAt (liftAt (j+k*2) (o.Z^j*o.quad t^k)) := by
  have hh : Level (dir 2 3) (o.Z^j) j := by
    simpa using level_pow (b := 2) (a := 3) o.levelZ j
  rw [lift_mul hh (level_pow (b := 2) (a := 3) (o.levelQ t) k),
    lift_pow (o.levelQ t),map_mul o.endAt,map_pow o.endAt,endQ,mul_pow,pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end Bud

omit [IsAlgClosed K] in
theorem Window.small (g : Window P Q R f J 3) (ho : Pair (exterior P) o)
    (hj : j+k*2 ≤ 39) (hn : (g.moment (o.Z^j*o.quad t^k)).coeff i ≠ 0) :
    2*i ≤ 8+3*j+k := by
  have hd := o.other.order t j k
  rw [(o.same t).1,(o.same t).2] at hd
  have := g.margin ho hj (o.weight_level t j k) (o.order t j k) hd hn
  omega

end J2.Twenty345.Reverse
