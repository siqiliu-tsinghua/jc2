module

public import J2.ThreeNinetyOne.Eleven.ShortCore
public import J2.ThreeNinetyOne.Eleven.SepticLow
public import J2.Check.Rewrite

/-! # Equations and certificates for the truncated cubic -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

open Septic.Test
namespace Solve

/-- The four remaining coordinates are p, v, g₂ and r₃.
The linear coefficient of g is 3p. -/
def right : ℕ → Term
  | 0 => ((1:ℕ):Term)
  | 1 => ((3:ℕ):Term)*var 2
  | 2 => var 5
  | 3 => var 23
  | 4 => var 29
  | 5 => var 31
  | 6 => var 37
  | _ => ((0:ℕ):Term)

def cubic : ℕ → Term
  | 0 => ((1:ℕ):Term)
  | 1 => var 17
  | 2 => var 19
  | 3 => var 7
  | _ => ((0:ℕ):Term)

def equation (i : ℕ) : Term :=
  ((5:ℕ):Term)*conv (der cubic) right i -
    (((2:ℕ):Term)*conv cubic (der right) i+var 13*back 3 right i)

def cube := conv (conv right right) right

def row (i : ℕ) : Check.Sum :=
  if i < 9 then (equation (1+i)).terms
  else (low2 cube ((1:ℕ):Term) (var 3) (var 11) (2+(i-9))).terms

def equations := (List.range 12).map row

open Check

/-- Each line proves that a power of the new polynomial is an explicit
linear combination of the earlier equations modulo seven. -/
structure Line where
  target : Check.Sum
  power : ℕ
  proof : Groups

def chain (ps : List Check.Sum) : List Line → Bool
  | [] => true
  | l::ls => modConsequence 7 ps l.target l.power l.proof && chain (l.target::ps) ls

theorem sound [CharP K 7] {σ : ℕ → K} {ps : List Check.Sum} {ls : List Line}
    (hh : Zeroes σ ps) (he : chain ps ls = true) :
    Zeroes σ ((ls.map Line.target).reverse ++ ps) := by
  induction ls generalizing ps with
  | nil => simpa using hh
  | cons l ls ih =>
    rw [chain,Bool.and_eq_true] at he
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using
      ih (hh.cons (hh.modConsequence he.1)) he.2

def check (ps : List Check.Sum) : Bool :=
  ps.length == 12 && (List.range 12).all (fun i =>
    modZero 7 (Check.minus (row i) ((ps[i]?).getD [])))

end Solve

end Short

end J2.ThreeNinetyOne.Eleven
