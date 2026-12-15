module

public import J2.DoubleSeven.Seeds

/-! # Checking all nonsymmetric pairs, including conjugate cube roots -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular

variable {K L : Type*} [CommRing K] [CommRing L]

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem simple : ∀ i j b, i ≠ j → (sample i j b (1:Fp)).test ≠ 0 := by decide +kernel

theorem both : ∀ i j b, Third.norm (sample i j b omega).test ≠ 0 := by decide +kernel

end Extra

end J2.DoubleSeven
