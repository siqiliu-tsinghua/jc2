module

public import J2.ThreeEightyFour.QuinticEquations

/-! # Extracting the ten scalar identities from the window -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {Z : K[X]}

open Check.SparseForm Slots

set_option maxHeartbeats 3000000 in
theorem Window.rows (s : Window f G Z) :
    Rows (Z.coeff 1) (Z.coeff 2) (Z.coeff 3) (Z.coeff 6)
      (Z.coeff 8) (Z.coeff 9) (Z.coeff 11) (Z.coeff 12) := by
  constructor
  · simpa only [row12,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get12 s
  · simpa only [row13,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get13 s
  · simpa only [row15,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get15 s
  · simpa only [row16,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match16 s (by decide) (by decide)
  · simpa only [row17,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match17 s (by decide) (by decide)
  · simpa only [row18,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match18 s (by decide) (by decide)
  · simpa only [row19,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match19 s (by decide) (by decide)
  · simpa only [row20,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match20 s (by decide) (by decide)
  · simpa only [row21,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match21 s (by decide) (by decide)
  · simpa only [row22,u,a,b,c,d,e,h,k,run_mul,run_sub,run_pow,run_add,
      run_neg,run_nat,run,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_natCast] using get_vanish match22 s (by decide) (by decide)

end J2.ThreeEightyFour.Quintic
