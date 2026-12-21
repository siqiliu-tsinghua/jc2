module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenVanish

/-! # Only the fifth root coordinate can survive -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Seven

variable {δ : K} {x : ℕ → ResidueField O} [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h u v 1 z a b U V 1 Z)
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x)

include y hs in
theorem only_c (ho : Off U V Z) :
    let ξ := tuple x
    ξ.s = 0 ∧ ξ.t = 0 ∧ ξ.a = 0 ∧ ξ.b = 0 ∧ ξ.j = 0 ∧ ξ.k = 0 ∧ ξ.c ≠ 0 := by
  obtain ⟨res,h₀,h₁,hr⟩ := reduce y hs ho
  obtain ⟨h₂,h₃,h₄,h₅,h₄₉,h₅₀,h₅₁⟩ := res.vanish ho
  refine ⟨h₂,h₃,h₄,h₅,h₄₉,h₅₀,?_⟩
  intro h₆
  obtain ⟨i,hi,hn⟩ := hs.active
  apply hn
  by_cases ht : i < 7
  · interval_cases i <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅ | exact h₆
  by_cases hu : i < 49
  · exact hr _ (by omega) hu
  interval_cases i <;> first | exact h₄₉ | exact h₅₀ | exact h₅₁

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
