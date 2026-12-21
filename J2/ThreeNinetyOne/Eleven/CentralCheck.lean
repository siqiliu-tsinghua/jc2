module

public import J2.ThreeNinetyOne.Eleven.CentralValues

/-! # Check the second correction in the missing rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


set_option maxHeartbeats 1800000 in
theorem rows_correct :
    ∀ i ∈ Finset.Icc 23 48, 343 ∣ value 481 i ∧
      7 ∣ leftCoeff 481 i ∧ 7 ∣ rightCoeff 481 i := by
  decide +kernel

end DoublePlus

end J2.ThreeNinetyOne.Eleven
