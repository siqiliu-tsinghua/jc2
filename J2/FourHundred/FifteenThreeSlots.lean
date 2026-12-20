module

public import J2.FourHundred.FifteenThreeStep

/-! # Odd entries in the six binomial expansions -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem row_0_1 (A B D E F : K[X]) :
    sumSix 0 A B D E F 1 =
      0 := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]

theorem row_0_3 (A B D E F : K[X]) :
    sumSix 0 A B D E F 3 =
      0 := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]

variable [CharZero K]

theorem row_1_3 (A B D E F : K[X]) :
    sumSix 1 A B D E F 3 =
      2187*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]

theorem row_1_5 (A B D E F : K[X]) :
    sumSix 1 A B D E F 5 =
      2187*E-1458*A*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_2_5 (A B D E F : K[X]) :
    sumSix 2 A B D E F 5 =
      4374*E-1458*A*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_2_7 (A B D E F : K[X]) :
    sumSix 2 A B D E F 7 =
      -1458*A*E-1458*B*D+972*A^2*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_3_7 (A B D E F : K[X]) :
    sumSix 3 A B D E F 7 =
      0 := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]

theorem row_3_9 (A B D E F : K[X]) :
    sumSix 3 A B D E F 9 =
      0 := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]

theorem row_4_9 (A B D E F : K[X]) :
    sumSix 4 A B D E F 9 =
      2916*B*F+2916*D*E-972*A^2*E-1944*A*B*D-324*B^3+540*A^3*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_4_11 (A B D E F : K[X]) :
    sumSix 4 A B D E F 11 =
      2916*E*F-1944*A*B*F-1944*A*D*E-972*B^2*E-972*B*D^2+540*A^3*E+1620*A^2*B*D
      +540*A*B^3-360*A^4*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_5_11 (A B D E F : K[X]) :
    sumSix 5 A B D E F 11 =
      7290*E*F-2430*A*B*F-2430*A*D*E-1215*B^2*E-1215*B*D^2+540*A^3*E+1620*A^2*B*D
      +540*A*B^3-315*A^4*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

theorem row_5_13 (A B D E F : K[X]) :
    sumSix 5 A B D E F 13 =
      -2430*A*E*F-2430*B*D*F-1215*B*E^2-1215*D^2*E+1620*A^2*B*F+1620*A^2*D*E
      +1620*A*B^2*E+1620*A*B*D^2+540*B^3*D-315*A^4*E-1260*A^3*B*D-630*A^2*B^3
      +210*A^5*B := by
  norm_num [sumSix,Finset.sum_range_succ,chooseThird,map_ofNat,-map_mul,
    power_two,power_one,Powers.eq_1,raw]
  ring

end J2.FourHundred.FifteenThree
