module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenForms

/-! # Kernel checks for weights eight and ten -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Seven.Form

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

theorem squareA_high : squareA.high := by decide +kernel

theorem squareA_low : ∀ i : Fin 6, squareA.low i := by decide +kernel

theorem squareA_verified : squareA.Verified := ⟨squareA_high,squareA_low⟩

theorem squareB_high : squareB.high := by decide +kernel

theorem squareB_low : ∀ i : Fin 6, squareB.low i := by decide +kernel

theorem squareB_verified : squareB.Verified := ⟨squareB_high,squareB_low⟩

end Seven.Form

end Thirteen

end J2.ThreeNinetyOne.Eleven
