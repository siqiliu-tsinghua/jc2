module

public import J2.ThreeNinetyOne.Eleven.ShortRoots

/-! # The first variation at the degree seven factor -/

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

namespace Edge
open Tangent Check.Packed

variable {x : ℕ → ResidueField O}

/-- The constant column is a lift modulo 49. Its fourth power is
1+X^7 modulo (49,X^49). -/
def lift : ℕ → ℕ
  | 0 => 1
  | 7 => 37
  | 14 => 29
  | 21 => 28
  | 28 => 42
  | 35 => 42
  | 42 => 28
  | _ => 0

def live (i : ℕ) := 0 < i ∧ i < 14 ∧ i ≠ 7
instance (i) : Decidable (live i) := by unfold live; infer_instance

def seed (i : ℕ) : Tangent.Layer :=
  ⟨lift i,0,0,0,if live i then Tangent.axis (i%7+3) else lit 0⟩

def target (i : ℕ) : Tangent.Layer :=
  if i = 0 ∨ i = 7 then ((1:ℕ):Tangent.Layer)
  else if i < 7 then ⟨0,0,0,0,scaleWord 4 (Tangent.axis (i+3))⟩ else ((0:ℕ):Tangent.Layer)

def zero (s : Tangent.Layer) : Prop := s.checked ∧ ∀ i : Fin 10, digit s.finalRow i % 7 = 0
instance (s : Tangent.Layer) : Decidable (zero s) := by unfold zero; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem correct : ∀ i : Fin 49, zero (pow4 seed i - target i) := by decide +kernel

def single (i b : ℕ) : Tangent.Layer :=
  ⟨0,0,0,0,scaleWord b (Tangent.axis (if i = 0 then 0 else i+3))⟩

def y₂ : ℕ → ℕ × ℕ
  | 0 | 7 => (4,3)
  | 1 | 8 => (5,2)
  | 2 | 9 => (6,1)
  | 3 => (0,5)
  | 4 => (1,1)
  | 5 => (2,2)
  | _ => (3,3)

def a₂ : ℕ → ℕ × ℕ
  | 0 | 7 => (2,3)
  | 1 | 8 => (3,5)
  | 2 | 9 => (4,5)
  | 3 => (5,3)
  | 4 => (6,6)
  | 5 => (0,0)
  | _ => (1,1)

def y₃ : ℕ → ℕ × ℕ
  | 0 | 7 => (6,1)
  | 1 | 8 => (0,5)
  | 2 => (1,1)
  | 3 => (2,2)
  | 4 => (3,3)
  | 5 => (4,4)
  | _ => (5,5)

def a₃ : ℕ → ℕ × ℕ
  | 0 | 7 => (3,2)
  | 1 | 4 | 8 => (0,0)
  | 2 => (5,3)
  | 3 => (6,5)
  | 5 => (1,4)
  | _ => (2,6)

def measure (f : ℕ → ℕ × ℕ) (i : ℕ) := single (f i).1 (f i).2

theorem check_y₂ : ∀ i : Fin 10, zero (high2 seed i - measure y₂ i) := by decide +kernel
theorem check_y₃ : ∀ i : Fin 9, zero (high3 seed i - measure y₃ i) := by decide +kernel

theorem check_a₂ : ∀ i : Fin 10, zero (((6:ℕ):Tangent.Layer)*
    low2 seed ((1:ℕ):Tangent.Layer) ((0:ℕ):Tangent.Layer) ((0:ℕ):Tangent.Layer) (2+i) - measure a₂ i) := by decide +kernel
theorem check_a₃ : ∀ i : Fin 9, zero (((2:ℕ):Tangent.Layer)*
    low3 seed ((1:ℕ):Tangent.Layer) ((0:ℕ):Tangent.Layer) ((0:ℕ):Tangent.Layer) (3+i) - measure a₃ i) := by decide +kernel

end Edge

end Short

end J2.ThreeNinetyOne.Eleven
