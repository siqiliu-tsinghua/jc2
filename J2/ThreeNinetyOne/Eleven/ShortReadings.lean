module

public import J2.ThreeNinetyOne.Eleven.ShortTriangular

/-! # Eight linear forms at the normalized first band -/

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

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Fine

def table : ℕ → ℕ → ℕ
  | 0, 4 => 2
  | 0, 5 => 6
  | 0, 7 => 1
  | 0, 8 => 5
  | 1, 0 => 3
  | 1, 4 => 2
  | 1, 5 => 3
  | 1, 9 => 4
  | 2, 0 => 5
  | 2, 4 => 4
  | 2, 5 => 1
  | 2, 6 => 5
  | 2, 9 => 5
  | 3, 0 => 2
  | 3, 6 => 5
  | 3, 7 => 5
  | 3, 9 => 1
  | 4, 6 => 2
  | 4, 7 => 5
  | 4, 8 => 3
  | 5, 0 => 5
  | 5, 4 => 5
  | 5, 5 => 2
  | 5, 6 => 2
  | 5, 9 => 4
  | 6, 9 => 2
  | 7, 0 => 2
  | 7, 7 => 3
  | 7, 8 => 3
  | 7, 9 => 5
  | _, _ => 0

def start (i : ℕ) : Tangent.Layer :=
  if i = 0 then ((1:ℕ):Tangent.Layer)
  else ⟨base i,0,0,0,Tangent.axis (i+3)⟩

def gap : Tangent.Layer := ⟨0,0,0,0,Tangent.axis 9⟩

def right (s : Tangent.Layer) (i : ℕ) : Prop :=
  s.checked ∧ ∀ j : Fin 10, digit s.finalRow j % 7 = table i j

instance (s : Tangent.Layer) (i : ℕ) : Decidable (right s i) := by
  unfold right; infer_instance

local notation "oneL" => ((1:ℕ):Tangent.Layer)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem check_mean : right (meanSlot start oneL oneL gap) 0 := by decide +kernel

theorem check_second : ∀ i : Fin 4, right
    (((6:ℕ):Tangent.Layer)*low2 start oneL oneL gap (2+i)) (1+i) := by decide +kernel

theorem check_third : ∀ i : Fin 3, right
    (((2:ℕ):Tangent.Layer)*low3 start oneL oneL gap (3+i)) (5+i) := by decide +kernel

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
