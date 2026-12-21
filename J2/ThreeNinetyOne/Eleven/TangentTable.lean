module

public import J2.ThreeNinetyOne.Eleven.TangentRows
public import J2.ThreeNinetyOne.Eleven.Binary

/-! # Reference directions for the two exponents congruent to six -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

def exponent (small : Bool) : ℕ := if small then 13 else 41

def tail (m k i : ℕ) : ℕ := if k ≤ i then DoubleMinus.binom m (i-k)%7 else 0

def seed (small : Bool) (i : ℕ) : Layer :=
  ⟨↑(DoubleMinus.binom (exponent small) i%7),
   ↑(if small then tail 11 2 i else 0),
   ↑(tail (if small then 13 else 34) 7 i),
   ↑(5*tail (if small then 13 else 27) 14 i%7),
   if 2 ≤ i then axis (i+2) else Check.Packed.lit 0⟩

def vel (small : Bool) : Layer := ⟨1,if small then 4 else 0,0,0,axis 51⟩
def gap (small : Bool) : Layer := ⟨2,if small then 2 else 0,0,0,axis 52⟩
def col (small : Bool) : Layer := ⟨4,if small then 3 else 0,0,0,axis 53⟩
def invCol : Layer := ⟨0,0,0,0,axis 54⟩

def fixedIndex (small : Bool) (i : ℕ) : ℕ :=
  if i = 67 then (if small then 4 else 1) else if i = 68 then 9 else 2

def table (small : Bool) (i : ℕ) : Layer :=
  if i < 67 then
    rows (seed small) ((1:ℕ):Layer) (vel small) (gap small) (col small) invCol i
  else ⟨0,0,0,0,axis (fixedIndex small i)⟩

set_option maxHeartbeats 2000000

theorem checked_seventeen : ∀ i : Fin 70, (table false i).checked := by decide +kernel

theorem checked_three : ∀ i : Fin 69, (table true i).checked := by decide +kernel

end Tangent

end J2.ThreeNinetyOne.Eleven
