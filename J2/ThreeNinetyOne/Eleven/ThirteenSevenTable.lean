module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenControl
public import J2.ThreeNinetyOne.Eleven.ThirteenTable

/-! # Corrected high columns for the seven-coordinate comparison -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed

namespace Seven

def unpack : List Mon → ℕ → Terms
  | [], _ => []
  | m::ms, u =>
    let l := unpack ms (u/8)
    if u%8 = 0 then l else (m,u%8)::l

def rise : Terms :=
  [((1,0,0,0,0,0,3),1),((1,0,0,0,0,1,2),4),((1,0,0,0,0,2,1),3),((1,0,0,0,0,3,0),6),
   ((3,0,0,0,0,0,2),1),((3,0,0,0,0,1,1),5),((3,0,0,0,0,2,0),1),((7,0,0,0,0,0,0),2)]

def drift (r : ℕ) : Terms := [((0,7,0,0,0,0,0),r)]

def third : ℕ → Terms
  | 0 => [((0,0,0,0,0,1,0),1)]
  | 2 => [((0,0,0,0,0,0,1),1)]
  | _ => []

def seed (f : ℕ → Terms) (i : ℕ) :=
  input (f i) (if i = 6 then Tangent.axis 4 else if 8 ≤ i then Tangent.axis (i-3) else lit 0)

def pair (i : ℕ) : Narrow.Layer layout :=
  (Jet.firstWeight i:Narrow.Layer layout)*input (drift 4) (Tangent.axis 2) +
    (Jet.nextWeight i:Narrow.Layer layout)*input (drift 3) (Tangent.axis 3)

def actual (f : ℕ → Terms) (i : ℕ) :=
  let v := Jet.rows (seed f) pair (fun i => input (third i) (lit 0)) i
  if i = 35 then v - input rise (scaleWord (-1) (Tangent.axis 1)) else v

abbrev Plan := List (ℕ × Terms)

def combine (row : ℕ → Narrow.Layer layout) : Plan → Narrow.Layer layout
  | [] => (0:ℕ)
  | (i,m)::l => input m (lit 0)*row i + combine row l

def table (f : ℕ → Terms) (p : Plan) := combine (actual f) p

def limit (i : ℕ) : ℕ := if i < 37 then 47 else 60

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
