module

public import J2.ThreeNinetyOne.Eleven.ThirteenFrame

/-! # Equation rows for the weighted five-coordinate comparison -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed

namespace Jet

def unpack : List Mon → ℕ → Terms
  | [], _ => []
  | m::ms, u =>
    let l := unpack ms (u/8)
    if u%8 = 0 then l else (m,u%8)::l

def firstWeight : ℕ → ℕ
  | 0 => 1
  | 2 => 1
  | 3 => 6
  | 4 => 4
  | 7 => 5
  | 9 => 5
  | _ => 0

def nextWeight : ℕ → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 3
  | 4 => 1
  | 8 => 5
  | 9 => 1
  | _ => 0

def seed (f : ℕ → Terms) (i : ℕ) :=
  input (f i) (if i = 6 then Tangent.axis 5 else if 8 ≤ i then Tangent.axis (i-2) else lit 0)

def pair (i : ℕ) : Wide.Layer layout :=
  (firstWeight i:Wide.Layer layout)*input [] (Tangent.axis 3) +
    (nextWeight i:Wide.Layer layout)*input [] (Tangent.axis 4)

def rows {R : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    (h y z : ℕ → R) (i : ℕ) : R :=
  if i < 26 then pow4 h (23+i)
  else if i < 47 then conv (pow4 h) h (28+(i-26))
  else if i < 57 then high2 h (i-47)-y (i-47)
  else high3 h (i-57)-z (i-57)

abbrev Plan := List (ℕ × Terms)

def combine (row : ℕ → Wide.Layer layout) : Plan → Wide.Layer layout
  | [] => (0:ℕ)
  | (i,m)::l => input m (lit 0)*row i + combine row l

def table (f : ℕ → Terms) (p : Plan) :=
  combine (rows (seed f) pair (fun _ => ((0:ℕ):Wide.Layer layout))) p

def phase (i : ℕ) : Mode := if i < 47 then .top else if i = 47 then .square else .cube

def limit (i : ℕ) : ℕ := if i < 37 then 47 else 66

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
