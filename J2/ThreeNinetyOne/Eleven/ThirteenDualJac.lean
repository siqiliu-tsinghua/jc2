module

public import J2.ThreeNinetyOne.Eleven.ThirteenDualDiff

/-! # The derivative of the mean and the rank of the pivot system -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Seven Check.Packed Check.LinearMod
namespace Dual

variable {ξ : Point K}

def flat (i : ℕ) : Step := ⟨entry i,lit 0⟩

def speedStep : Step := ⟨1,Tangent.axis 0⟩

def tilt := meanSlot flat ((1:ℕ):Step) speedStep ((0:ℕ):Step)

def seed (i : ℕ) : Step :=
  ⟨entry i,if i = 6 then Tangent.axis 0 else if 8 ≤ i then Tangent.axis (i-7) else lit 0⟩

def slopeAt (i : ℕ) :=
  main seed ((1:ℕ):Step) ((0:ℕ):Step) ((0:ℕ):Step) ((0:ℕ):Step) i

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem degree_one : Septic.Cut.Aligned 1 tilt.lin 1 := by decide +kernel

theorem aligned : ∀ i : Fin 42, Septic.Cut.Aligned 42 (slopeAt i).lin (jac i) := by
  decide +kernel

theorem full_rank : ∀ i j : Fin 42,
    (product 42 (packed invJac) (packed jac) i j-identity i j) % 7 = 0 := by
  decide +kernel

theorem injective [CharP K 7] {x : ℕ → K} (h : ∀ i < 42, action 42 (packed jac) x i = 0) :
    ∀ i < 42, x i = 0 :=
  Check.LinearMod.injective (p:=7) (by intro i j; rw [sub_self,Int.zero_emod]) full_rank h

end Dual

end Thirteen

end J2.ThreeNinetyOne.Eleven
