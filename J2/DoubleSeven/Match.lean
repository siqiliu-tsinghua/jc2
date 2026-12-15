module

public import J2.DoubleSeven.Seeds

/-! # Verifying the seed units and the two root parameterizations -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular

variable {K L : Type*} [Field K] [Field L] {i j : Fin 5}
local instance : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩

def Matches (i : Fin 5) (K : Type*) [Field K] : Prop :=
  ((mark i).z:K) ≠ 0 ∧ ((seed i).r:K)-1 ≠ 0 ∧ ((seed i).m:K) ≠ 0 ∧
  ((mark i).z:K)*(seed i).r = (mark i).l6 ∧ ((mark i).z:K)*(seed i).s = (mark i).l7 ∧
  ((mark i).z:K)^5*(seed i).m = (mark i).p7*((mark i).q10:K) ∧
  (11*((seed i).r:K)-21)*((seed i).i:K) = 1 ∧ ratio i i (1:K) = -1

def Transition (i j : Fin 5) (K : Type*) [Field K] : Prop :=
  ((seed i).m:K) ≠ -((seed j).m:K) ∧
  ((seed i).m:K)*ratio i j (1:K)^3 = -((seed j).m:K) ∧
  ratio i j (1:K)*inverse i j (1:K) = 1 ∧
  (((seed i).r:K)-1)*(scale i j false K)^2 = ((seed j).r:K)-1

instance [DecidableEq K] : Decidable (Matches i K) := by unfold Matches; infer_instance
instance [DecidableEq K] : Decidable (Transition i j K) := by unfold Transition; infer_instance

theorem matches_map (φ : K →+* L) (h : Matches i K) : Matches i L := by
  obtain ⟨a,b,c,d,e,f,g,t⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using φ.injective.ne a
  · simpa using φ.injective.ne b
  · simpa using φ.injective.ne c
  · simpa using congrArg φ d
  · simpa using congrArg φ e
  · simpa using congrArg φ f
  · simpa [map_ofNat] using congrArg φ g
  · simpa [ratio] using congrArg φ t

theorem transition_map (φ : K →+* L) (h : Transition i j K) : Transition i j L := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · simpa using φ.injective.ne a
  · simpa [ratio] using congrArg φ b
  · simpa [ratio,inverse] using congrArg φ c
  · simpa [scale] using congrArg φ d

theorem matched [CharP K 5189] (i : Fin 5) : Matches i K :=
  matches_map (ZMod.castHom (dvd_refl 5189) K)
    ((by decide +kernel : ∀ i, Matches i Fp) i)

theorem transition [CharP K 5189] (i j : Fin 5) : Transition i j K :=
  transition_map (ZMod.castHom (dvd_refl 5189) K)
    ((by decide +kernel : ∀ i j, Transition i j Fp) i j)

end Extra

end J2.DoubleSeven
