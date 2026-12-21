module

public import J2.ThreeNinetyOne.Eleven.SingleCompact

/-! # The two tables at zero first velocity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed

namespace Flat

/-- The monomial labels 2, 3, 5 denote the second coefficient, the variation
of the seventh coefficient and the first velocity respectively. -/
def generators (plain : Bool) : List (ℕ × ℕ) :=
  if plain then [(125,1),(20,2),(12,3),(16,4)] else [(125,1),(4,2)]

def tilt (plain : Bool) (i : ℕ) : Check.Sum :=
  if plain then
    match i with
    | 3 => [(4,3)]
    | 4 => [(8,1)]
    | 8 | 15 => [(4,3),(8,1)]
    | 9 | 16 => [(4,5),(8,6)]
    | 10 => [(4,1),(8,4)]
    | 17 => [(4,5),(8,4)]
    | 18 => [(8,6)]
    | _ => []
  else []

def tail (plain : Bool) (i : ℕ) : Check.Sum :=
  let D : ℤ := slope plain
  match i with
  | 2 => [(2,1)]
  | 7 | 8 => [(3,1)]
  | 9 => [(2,2*D),(6,1)]
  | 14 | 15 => [(3,D),(9,2)]
  | 16 => [(2,D^2%7),(6,D),(18,2)]
  | _ => []

def seed (plain : Bool) (i : ℕ) : Expansion :=
  let c := sample plain i
  ⟨c,Check.emit 1 c (Check.add (tail plain i) (tilt plain i)),
    if i < 2 then lit 0 else Tangent.axis (3+i)⟩

def vel : Expansion := ⟨0,[(5,1)],lit 0⟩

def gap : Expansion := ⟨0,[],Tangent.axis 52⟩

def fixedIndex (i : ℕ) : ℕ :=
  if i = 65 then 5 else if i = 66 then 10 else if i = 67 then 3 else 4

def table (plain : Bool) (i : ℕ) : Expansion :=
  if i < 65 then compact (generators plain) (seed plain) vel ((1:ℕ):Expansion) gap i
  else ⟨0,[],Tangent.axis (fixedIndex i)⟩

end Flat

end Single

end J2.ThreeNinetyOne.Eleven
