module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualRead

/-! # Forty-two pivot equations, residual rows and four translated coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven
namespace Dual

section Rows
variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def resp₂ (h : ℕ → R) (v z a : R) (i : ℕ) :=
  ((6:ℕ):R)*(((37*38:ℕ):R)*high2 h i-a*low2 h ((1:ℕ):R) v z (2+i))

def resp₃ (h : ℕ → R) (v z b : R) (i : ℕ) :=
  ((2:ℕ):R)*(((31*32*33:ℕ):R)*high3 h i-b*low3 h ((1:ℕ):R) v z (3+i))

def main (h : ℕ → R) (v z a b : R) (i : ℕ) :=
  if i < 26 then pow4 h (23+i)
  else if i < 35 then conv (pow4 h) h (28+(i-26))
  else if i < 40 then resp₂ h v z a (if i < 38 then i-35 else i-34)
  else resp₃ h v z b (if i = 40 then 0 else 2)

def rest (h : ℕ → R) (v z a b : R) (i : ℕ) :=
  if i < 4 then resp₂ h v z a (6+i)
  else resp₃ h v z b (if i = 9 then 9 else i-1)

def upper (h : ℕ → R) (v : R) :=
  Twin.denom*Twin.portion h 0*Twin.slope h v 1 -
    Twin.denom*Twin.portion h 1*Twin.slope h v 0

def lower (h : ℕ → R) (v z : R) :=
  Twin.divided h v z 0*Twin.slope h v 1 - Twin.divided h v z 1*Twin.slope h v 0

def translate (h : ℕ → R) (k : ℕ) :=
  acc (fun i =>
    let x := ((Nat.choose i k):R)*pow4 h i
    if (i-k)%2 = 0 then x else ((0:ℕ):R)-x) 23

def tests (h : ℕ → R) (v a b : R) (i : ℕ) :=
  let z := ((0:ℕ):R)
  let u := ((1:ℕ):R)
  if i < 42 then main h v z a b i
  else if i < 52 then rest h v z a b (i-42)
  else if i < 56 then translate h (9+(i-52))
  else if i < 58 then (if i = 56 then a else b)*meanSlot h u v z
  else if i = 58 then upper h u-b*lower h v z
  else upper h u-upper h z

end Rows

def poles (j : Bool) : Terms :=
  if j then [((0,0,0,0,0,0,1),1)] else [((0,0,0,0,0,1,0),1)]

def test (root : ℕ → Terms) (speed : Terms) (i : ℕ) :=
  tests (fun j => put (root j)) (put speed) (put (poles false)) (put (poles true)) i

def Checked (root : ℕ → Terms) (speed : Terms) (rhs : ℕ → Terms) (i : ℕ) :=
  supported 1 (rhs i) ∧ Valid (test root speed i-put (rhs i))

instance (root : ℕ → Terms) (speed : Terms) (rhs : ℕ → Terms) (i : ℕ) :
    Decidable (Checked root speed rhs i) := by unfold Checked; infer_instance

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
