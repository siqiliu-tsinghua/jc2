module

public import J2.LightEight.Table

/-! # The first two columns of each normalized moment system -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}

theorem fixed_pow (Z : K[X]) (i : ℕ) : (fixedJet Z).power i = ⟨Z^i,0,0,0⟩ := by
  induction i with
  | zero => simp [Four.power]
  | succ i ih => rw [Four.power,ih]; simp [Four.mul,fixedJet,pow_succ]

theorem Table.extract (o : Table w b t E F G H) (r j l k i n : ℕ) (hr : r ≤ 3)
    (hm : l+k+i ≤ r) (hc : (16:ℤ)*j-8*l-k+8*i ≤ 8*r+23) (ht : 2*r+1 = j+k+n)
    (h : Z = combine F G H (probeJet w b t E j l k i) r) : rho n Z = 0 :=
  h.symm ▸ o.moment r j l k i n hr hm hc ht

namespace Table
variable (o : Table w b t E F G H)
include o

theorem col10 (hi : i < 2) :
    rho 3 ((X-C w)^i*F) = 0 := by
  refine o.extract 1 0 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    one_mul,mul_one,zero_mul,mul_zero,add_zero]

theorem col11 (hi : i < 2) :
    rho 2 ((X-C w)^i*(F-span K*E)) = 0 := by
  refine o.extract 1 1 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  ring

theorem col20 (hi : i < 3) :
    rho 5 ((X-C w)^i*G) = 0 := by
  refine o.extract 2 0 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    one_mul,mul_one,zero_mul,mul_zero,add_zero]

theorem col21 (hi : i < 3) :
    rho 4 ((X-C w)^i*(G-span K*E*F)) = 0 := by
  refine o.extract 2 1 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  ring

theorem col30 (hi : i < 4) :
    rho 7 ((X-C w)^i*H) = 0 := by
  refine o.extract 3 0 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    one_mul,mul_one,zero_mul,mul_zero,add_zero]

theorem col31 (hi : i < 4) :
    rho 6 ((X-C w)^i*(H-span K*E*G)) = 0 := by
  refine o.extract 3 1 0 0 i _ (by decide) (by omega) (by omega) (by decide) ?_
  simp only [combine,probeJet,fixed_pow,Four.power,Four.mul,Four.get,
    leftJet,one_mul,mul_one,zero_mul,mul_zero,add_zero]
  ring

end Table

end J2.LightEight
