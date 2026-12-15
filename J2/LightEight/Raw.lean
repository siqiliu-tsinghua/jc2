module

public import J2.LightEight.Trim

/-! # Zeroth rows, endpoint balance and vanishing of the constant correction -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable [CharZero K] [IsAlgClosed K]

structure Raw (P Q R W : Plane K) (f : K[X]) (J α a b c u w τ v : K) (F G H : K[X]) : Prop where
  twin : Twin P Q R f J
  clear : Clearing P Q W
  rows : Rows W α F G H
  tests : Tests P Q a b c u w τ v

namespace Raw

variable (o : Raw P Q R W f J α a b c u w τ v F G H)
include o

theorem centers : c+u = 1 := by
  have h := o.rows.read0 o.twin o.clear (o.tests.vanish 0 1 0 0 0 (by decide) (by decide) (by decide))
  simp only [probe4,pow_one,pow_zero,mul_one,pair_eq,coeff_affine] at h
  simp [residue_one] at h
  exact (sub_eq_zero.mp h).symm

theorem base : border (pair a c u) = span K := by
  rw [← coeffX_zero,pair_eq,coeff_affine,o.centers,span]
  norm_num
  ring

theorem double (hv : Vanishes P Q (pair a c u^2*U) 1) :
    (border U).eval 1*F.eval 1 - (border U).eval 0*F.eval 0 = 0 := by
  have h := o.rows.read1 o.twin o.clear hv
  have he : rho 1 (coeffX (pair a c u^2*U) 1) = 0 := by
    rw [residue_one,pow_two]
    norm_num [coeffX_mul,Finset.sum_range_succ,coeffX_zero,o.base,span]
  rw [he,add_zero,coeffX_zero,map_mul (border (K := K)),map_pow (border (K := K)),o.base,mul_assoc,rho_shift _ 2 1,
    residue_one,eval_mul,eval_mul] at h
  exact h

theorem balance : (1-w)*F.eval 1+w*F.eval 0 = 0 := by
  have h := o.tests.vanish 1 2 1 0 0 (by decide) (by decide) (by decide)
  simp only [probe4,pow_zero,pow_one,mul_one] at h
  have hh := o.double h
  simp [bar,map_sub,border_y,border_x] at hh
  linear_combination hh

theorem correction (hd : F.eval 1-F.eval 0 ≠ 0) : v = 0 := by
  have h := o.tests.vanish 1 2 0 1 0 (by decide) (by decide) (by decide)
  simp only [probe4,pow_zero,pow_one,mul_one] at h
  have hh := o.double h
  simp [extra,o.base,span,border_x] at hh
  apply (mul_eq_zero.mp (show v*(F.eval 1-F.eval 0) = 0 from ?_)).resolve_right hd
  linear_combination -hh

end Raw

end J2.LightEight
