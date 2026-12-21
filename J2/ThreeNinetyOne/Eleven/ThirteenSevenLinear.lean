module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenForms

/-! # High and low parts of the two mixed equations -/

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

theorem first_high : first.high := by decide +kernel

theorem first_low : ∀ i : Fin 6, first.low i := by decide +kernel

theorem first_verified : first.Verified := ⟨first_high,first_low⟩

theorem second_high : second.high := by decide +kernel

theorem second_low : ∀ i : Fin 6, second.low i := by decide +kernel

theorem second_verified : second.Verified := ⟨second_high,second_low⟩

end Seven.Form

end Thirteen

end J2.ThreeNinetyOne.Eleven
