module

public import J2.ThreeNinetyOne.Eleven.ThirteenChord

/-! # Dividing the two resonant rows over the original field -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic
namespace Twin

section
variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def denom : R := ((31*32*33:ℕ):R)

/-- At offsets 1 and 8 every coefficient in the high row has a factor 7. -/
def portion (f : ℕ → R) (r : ℕ) :=
  acc (fun j => (((5+r:ℕ):R)-(j:R))*f j*pow6 f (35+7*r-j)) (2+7*r)

def slope (f : ℕ → R) (v : R) (r : ℕ) :=
  let i := 4+7*r
  ((0:ℕ):R) - denom*((6:ℕ):R)*(((12:ℕ):R)*f (i-2) +
    ((24:ℕ):R)*v*((i:R)-((8:ℕ):R))*f (i-3))

/-- Remainder after extracting the part linear in the half-difference squared. -/
def divided (f : ℕ → R) (v z : R) (r : ℕ) :=
  let i := 4+7*r
  let a := move 0 ((1:ℕ):R) v (move 1 ((1:ℕ):R) v f)
  let b := force3 f ((1:ℕ):R) v z
  let c := peel f 6 31 0 b
  let d := peel f 6 31 1 c
  let e (j : ℕ) := (((1+j:ℕ):R)-((6*r:ℕ):R))*f (i-j)
  denom*((6:ℕ):R)*(((((8*r:ℕ):R)-((3:ℕ):R))*a i)+
    (((8*r:ℕ):R)-((4:ℕ):R))*v*a (i-1)) -
    ((32*33:ℕ):R)*b 0*e 0 - ((33:ℕ):R)*c 1*e 1 - d 2*e 2

def diff (f : ℕ → R) (v z b : R) (r : ℕ) :=
  denom*portion f r - b*divided f v z r

def cross (f : ℕ → R) (v z b : R) :=
  diff f v z b 0 * slope f v 1 - diff f v z b 1 * slope f v 0
end

theorem high (f : ℕ → K) (hr : i < 2) :
    high3 f (1+7*i) = 7*portion f i := by
  interval_cases i <;> norm_num [high3,portion,acc] <;> ring

set_option maxHeartbeats 800000 in
theorem lower (f : ℕ → K) (hr : i < 2) :
    low3 f 1 v z (3+(1+7*i)) = 7*divided f v z i + z*slope f v i := by
  interval_cases i <;> norm_num [low3,divided,slope,denom,peel,force3,move,back] <;> ring

variable [CharZero K]
theorem extract (y : Simultaneous h v z c e) (he : e ≠ 0) (hr : i < 2) :
    z * e⁻¹ * slope h.coeff v i = 7 * diff h.coeff v z e⁻¹ i := by
  have ht := y.three (1+7*i) (by omega)
  rw [row3,lower _ hr,high _ hr] at ht
  unfold diff denom
  push_cast
  field_simp
  linear_combination 31*32*33*ht

theorem relation (y : Simultaneous h v z c e) (he : e ≠ 0) :
    cross h.coeff v z e⁻¹ = 0 := by
  apply mul_left_cancel₀ (show (7:K) ≠ 0 by norm_num)
  rw [cross,mul_sub,← mul_assoc,← mul_assoc,← extract y he (by decide),
    ← extract y he (by decide),mul_zero]
  ring

end Twin

end Thirteen

end J2.ThreeNinetyOne.Eleven
