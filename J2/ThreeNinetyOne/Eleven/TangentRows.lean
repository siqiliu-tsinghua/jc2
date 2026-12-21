module

public import J2.ThreeNinetyOne.Eleven.TangentTest
public import J2.ThreeNinetyOne.Eleven.Positive98

/-! # Finite coefficient operations for the two response equations -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

variable {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]

def acc (f : ℕ → R) : ℕ → R
  | 0 => ((0:ℕ):R)
  | n+1 => acc f n+f n

/-- Force the index before looking up a coefficient, so the kernel can share
computations at equal indices in nested convolutions. -/
def atIndex (f : ℕ → R) : ℕ → R
  | 0 => f 0
  | i+1 => f (i+1)

omit [NatCast R] [Add R] [Sub R] [Mul R] in
@[simp] theorem atIndex_eq (f : ℕ → R) (i : ℕ) : atIndex f i = f i := by cases i <;> rfl

def conv (f g : ℕ → R) (i : ℕ) :=
  acc (fun j => atIndex f j*atIndex g (i-j)) (i+1)

def der (f : ℕ → R) (i : ℕ) := (i:R)*f i

def back (k : ℕ) (f : ℕ → R) (i : ℕ) :=
  if k ≤ i then f (i-k) else ((0:ℕ):R)

def move (k : ℕ) (u v : R) (f : ℕ → R) (i : ℕ) :=
  (((8*i+5*k:ℕ):R)-((48:ℕ):R))*u*f i+
    (((8*i+4*k:ℕ):R)-((56:ℕ):R))*v*back 1 f i

def force2 (h : ℕ → R) (u v z : R) (i : ℕ) :=
  ((2:ℕ):R)*z*((i:R)-((7:ℕ):R))*back 2 h i - move 0 u v (move 1 u v h) i

def force3 (h : ℕ → R) (u v z : R) (i : ℕ) :=
  let a := move 0 u v (move 1 u v h)
  ((6:ℕ):R)*(move 0 u v a i-((5:ℕ):R)*u*a i-((4:ℕ):R)*v*back 1 a i-
    ((12:ℕ):R)*u*z*back 2 h i-((24:ℕ):R)*v*z*((i:R)-((8:ℕ):R))*back 3 h i)

def peel (h : ℕ → R) (m n j : ℕ) (a : ℕ → R) (i : ℕ) :=
  ((n+j:ℕ):R)*a i-a j*(((n+j:ℕ):R)-((m*(i-j):ℕ):R))*back j h i

def low2 (h : ℕ → R) (u v z : R) :=
  peel h 7 37 1 (peel h 7 37 0 (force2 h u v z))

def low3 (h : ℕ → R) (u v z : R) :=
  peel h 6 31 2 (peel h 6 31 1 (peel h 6 31 0 (force3 h u v z)))

def pow4 (h : ℕ → R) := conv (conv h h) (conv h h)

def pow6 (h : ℕ → R) := conv (pow4 h) (conv h h)

def high2 (h : ℕ → R) (i : ℕ) :=
  acc (fun j => h j*(conv (pow6 h) (der h) (39+(i-j))-
    (j:R)*conv (pow6 h) h (39+(i-j)))) (i+1)

def high3 (h : ℕ → R) (i : ℕ) :=
  acc (fun j => (((34+(i-j):ℕ):R)-((6*j:ℕ):R))*h j*pow6 h (34+(i-j))) (i+1)

def meanAux (h : ℕ → R) (u v : R) : ℕ → ℕ → R
  | 0 => fun _ => ((0:ℕ):R)
  | k+1 => fun i => ((0:ℕ):R)-move 1 u v h i-
      acc (fun j => h (i-j)*atIndex (meanAux h u v k) j) i

def meanSlot (h : ℕ → R) (u v z : R) :=
  let a := meanAux h u v 6
  let b (j : ℕ) := conv a a j - (if j = 2 then z else ((0:ℕ):R))
  conv (conv a (conv (conv b b) b)) (fun j => b j-der b j) 5

def rows (h : ℕ → R) (u v z c e : R) (i : ℕ) : R :=
  if i < 26 then pow4 h (23+i)
  else if i < 47 then conv (pow4 h) h (28+(i-26))
  else if i = 47 then meanSlot h u v z
  else if i < 58 then low2 h u v z (2+(i-48))-c*((37*38:ℕ):R)*high2 h (i-48)
  else e*low3 h u v z (3+(i-58))-((31*32*33:ℕ):R)*high3 h (i-58)

end Tangent

end J2.ThreeNinetyOne.Eleven
