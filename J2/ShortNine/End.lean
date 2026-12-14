module

public import J2.ShortNine.Data
public import J2.Path.Apply

/-! # The nonresonant ninefold corner at degrees 110 and 275 -/

@[expose] public section
noncomputable section
namespace J2.ShortNine
open Polynomial IsLocalRing TwoTwenty

variable {K : Type*} [Field K]

theorem impossible [CharP K 31] {k f : Polynomial K} (hw : Feasible k)
    (hf : GD.Agree 31 (k^2) f) (hs : Shape f) : False := by
  cases hs with
  | two a ha =>
    rw [← mul_one (Good.linear a^2),← pow_zero (Good.linear (0:K))] at hf
    exact exclude (normalize hw ha hf) checkedTwo
  | one a b ha => exact exclude (normalize hw ha hf) checkedOne
  | seven a b ha => exact exclude (normalize hw ha hf) checkedSeven

theorem third [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (g : Routed P Q H z 2 5 45 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩) : False := by
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 31)
  let E := AlgebraicClosure (ResidueField A)
  let φ := (algebraMap (ResidueField A) E).comp (residue A)
  obtain ⟨k,f,hw,hf,hs⟩ := input g.toBranch φ
  exact impossible hw hf hs

end J2.ShortNine
