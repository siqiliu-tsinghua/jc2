module

public import J2.LightEight.Cubic

/-! # Extract the four longest third-row moments -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}
namespace Table
variable (o : Table w b t E F G H)
include o

set_option maxHeartbeats 850000 in
theorem row21 (hi : i < 2) :
    rho 5 (axis w^(2+i)*row₃ w F G H+axis w^(1+i)*rem21 w b E (row₂ w F G)) = 0 := by
  refine o.extract 3 2 1 0 (1+i) _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,rightJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  simp only [rem21,axis,row₃,row₂,var₂,var₃,o.mean,pow_add]
  ring

set_option maxHeartbeats 850000 in
theorem row32 (hi : i < 2) :
    rho 4 (axis w^(2+i)*row₃ w F G H+axis w^i*rem32 w b E (row₂ w F G)) = 0 := by
  refine o.keep 3 3 2 0 i _ (by decide) (by omega) (by omega) (by decide)
    ⟨axis w^i*(C b^2*(mid w-2*span K*E)-2*C b*axis w*E^2),?_⟩
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,rightJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  simp only [rem32,axis,row₃,row₂,var₂,var₃,o.mean,pow_add]
  ring

end Table

end J2.LightEight
