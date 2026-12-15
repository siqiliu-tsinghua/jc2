module

public import J2.LightEight.Agree

/-! # Three quadratic moment conditions after cancellation of the span -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

theorem Table.keep (o : Table w b t E F G H) (r j l k i n : ℕ) (hr : r ≤ 3)
    (hm : l+k+i ≤ r) (hc : (16:ℤ)*j-8*l-k+8*i ≤ 8*r+23) (ht : 2*r+1 = j+k+n)
    (h : span K^n ∣ combine F G H (probeJet w b t E j l k i) r - Z) : rho n Z = 0 :=
  (rho_congr h).symm.trans (o.moment r j l k i n hr hm hc ht)

def row₂ (w : K) (F G : K[X]) := var₂ F G + mid w^2

namespace Table
variable (o : Table w b t E F G H)
include o

theorem second21 (hi : i < 2) :
    rho 3 ((X-C w)^i*((X-C w)*row₂ w F G-C b*span K^2*mid w)) = 0 := by
  refine o.keep 2 2 1 0 i _ (by decide) (by omega) (by omega) (by decide)
    ⟨(X-C w)^i*C b*E,?_⟩
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,rightJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  rw [row₂,var₂,o.mean]
  ring

theorem second32 :
    rho 2 ((X-C w)^2*(row₂ w F G-span K*E*mid w)) = 0 := by
  refine o.keep 2 3 2 0 0 _ (by decide) (by decide) (by decide) (by decide)
    ⟨(X-C w)^2*E^2-2*C b*(X-C w)*(mid w-2*span K*E)+C b^2*span K^2,?_⟩
  simp only [combine,probeJet,Four.power,Four.mul,Four.get,
    leftJet,rightJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  rw [row₂,var₂,o.mean]
  ring

theorem second_extra :
    rho 2 ((X-C w)*(row₂ w F G-span K*E*mid w)-C t*span K*mid w) = 0 := by
  refine o.keep 2 2 0 1 0 _ (by decide) (by decide) (by decide) (by decide)
    ⟨(X-C w)*E^2-C b*(mid w-2*span K*E)+C t*E,?_⟩
  simp only [combine,probeJet,Four.power,Four.mul,Four.get,
    leftJet,corrected,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  rw [row₂,var₂,o.mean]
  ring

end Table

end J2.LightEight
