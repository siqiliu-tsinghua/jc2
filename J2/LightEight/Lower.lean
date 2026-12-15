module

public import J2.LightEight.Cubic

/-! # Shorter third-row moments and two corrected tests -/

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
theorem row43 :
    rho 3 (axis w^3*row₃ w F G H+rem43 w b E (row₂ w F G)) = 0 := by
  refine o.keep 3 4 3 0 0 _ (by decide) (by decide) (by decide) (by decide)
    ⟨-axis w^3*E^3+6*C b*axis w^2*E*mid w-9*C b*axis w^2*span K*E^2+
      3*C b^2*span K*axis w*(mid w-3*span K*E)-C b^3*span K^3,?_⟩
  simp only [combine,probeJet,Four.power,Four.mul,Four.get,
    leftJet,rightJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  simp only [rem43,axis,row₃,row₂,var₂,var₃,o.mean]
  ring

set_option maxHeartbeats 850000 in
theorem rowX :
    rho 3 (axis w^2*row₃ w F G H+remX w b t E (row₂ w F G)) = 0 := by
  refine o.keep 3 3 1 1 0 _ (by decide) (by decide) (by decide) (by decide)
    ⟨-axis w^2*E^3+4*C b*axis w*E*mid w-6*C b*axis w*span K*E^2+C b^2*span K*(mid w-3*span K*E)-
      C t*axis w*E^2+C t*C b*(mid w-2*span K*E),?_⟩
  simp only [combine,probeJet,Four.power,Four.mul,Four.get,
    leftJet,rightJet,corrected,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  simp only [remX,axis,row₃,row₂,var₂,var₃,o.mean]
  ring

set_option maxHeartbeats 850000 in
theorem rowY :
    rho 2 (axis w^2*row₃ w F G H+remY w t E (row₂ w F G)) = 0 := by
  refine o.keep 3 3 0 2 0 _ (by decide) (by decide) (by decide) (by decide)
    ⟨axis w^2*(3*E^2*mid w-4*span K*E^3)-2*C b*axis w*(row₂ w F G-3*span K*E*mid w+6*(span K*E)^2)+
      C b^2*span K^2*(mid w-4*span K*E)+4*C t*axis w*E*mid w-6*C t*axis w*span K*E^2+
      2*C t*C b*span K*(mid w-3*span K*E)+C t^2*(mid w-2*span K*E),?_⟩
  simp only [combine,probeJet,Four.power,Four.mul,Four.get,
    leftJet,corrected,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  simp only [remY,axis,row₃,row₂,var₂,var₃,o.mean]
  ring

end Table

end J2.LightEight
