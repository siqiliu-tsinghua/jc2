module

public import J2.ThreeNinetyOne.Eleven.SepticFrame
public import J2.ThreeNinetyOne.Eleven.SepticDeep

/-! # The common equations for both sizes of the second multiplier -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Block

def repeatAt (i : ℕ) : ℕ := if i = 0 then 1 else if i = 7 then 6 else if i = 14 then 1 else 0
def shift (i : ℕ) : ℕ := if i = 13 then 1 else 0
def fifth (i : ℕ) : ℕ := if i = 2 then 6 else if i = 9 then 2 else 0
def sixth (i : ℕ) : ℕ := if i = 3 then 2 else if i = 10 then 3 else 0
def extra (i : ℕ) : ℕ := if i = 12 then 4 else 0

section Ops
variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def power (p : R) : ℕ → R
  | 0 => ((1:ℕ):R)
  | j+1 => power p j * p

def adjust (h : ℕ → R) (p : R) (i : ℕ) : R :=
  let f := conv (pow4 h) h
  if i < 35 then f i
  else f i - (Nat.choose 10 (i%7):R)*power p (i%7)*f (i-i%7)

def source (h : ℕ → R) (p v z : R) (i : ℕ) : R :=
  low2 h ((1:ℕ):R) v z (2+i) - ((37*38*6:ℕ):R)*power p 5*high2 h i

def left (h : ℕ → R) (p v z r a : R) (i : ℕ) : R :=
  ((6:ℕ):R)*(source h p v z i - (repeatAt i:R)*source h p v z 0 -
    ((37*38:ℕ):R)*(shift i:R)*r) - (height i:R)*a

def middle (h : ℕ → R) (p v z r : R) (i : ℕ) : R :=
  ((2:ℕ):R)*(low3 h ((1:ℕ):R) v z (3+i) - ((31*32*33:ℕ):R)*
    (((7:ℕ):R)*power p 5*(fifth i:R)+((7:ℕ):R)*power p 6*(sixth i:R)+(extra i:R)*r))

def right (h : ℕ → R) (r : R) (i : ℕ) : R :=
  high3 h i - (fifth i:R)*r

def equations (h : ℕ → R) (p v z r a : R) (fix : ℕ → R) (i : ℕ) : R :=
  if i < 32 then pow4 h (23+i)
  else if i < 53 then adjust h p (28+(i-32))
  else if i < 56 then fix i
  else if i = 56 then meanSlot h ((1:ℕ):R) v z
  else if i = 57 then p*source h p v z 0
  else if i < 74 then left h p v z r a (i-58)
  else if i < 89 then middle h p v z r (i-74)
  else right h r (i-89)

end Ops

theorem power_eq (p : K) (j : ℕ) : power p j = p^j := by
  induction j with
  | zero => simp [power]
  | succ j h => rw [power,h,pow_succ]

def fixedIndex (i : ℕ) : ℕ := if i = 53 then 7 else if i = 54 then 13 else 20

open Single Check.Packed

def seed (f : ℕ → Series.Terms) (i : ℕ) :=
  Series.input (f i) (if i = 0 then lit 0 else Tangent.axis (6+i))

def table (f : ℕ → Series.Terms) (i : ℕ) : Wide.Layer Series.layout :=
  let p := Series.input [((1,0,0,0,0),1)] (lit 0)
  let r := Series.input [((0,0,1,0,0),1)] (lit 0)
  let v := Series.input [((1,0,0,0,0),8),((0,0,0,1,0),1)] (lit 0)
  let z := Series.input [((0,0,0,0,1),1)] (lit 0)
  let a := Series.input [] (Tangent.axis 1)
  equations (seed f) p v z r a (fun j => Series.input [] (Tangent.axis (fixedIndex j))) i

end Block

end Septic

end J2.ThreeNinetyOne.Eleven
