module

public import J2.TwentyFour396.Binomial

/-! # Effect of the common translation on the first five coefficients of the cube root -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K]

def corrected (L : K[X]) (p : ℕ → K[X]) : ℕ → K[X]
  | 0 => p 0
  | 1 => p 1 + 3*L*p 0
  | 2 => p 2 + 2*L*p 1 + 3*L^2*p 0
  | 3 => p 3 + L*p 2 + L^2*p 1 + L^3*p 0
  | 4 => p 4
  | 5 => p 5 - L*p 4
  | _ => 0

theorem upper_one (L : K[X]) (Q : Plane K) :
    let u := corrected L (coeffX Q)
    upper L (coeffX (Q^3)) 8 = 3*u 0^2*u 1 := by
  norm_num [upper,Finset.sum_range_succ,Nat.choose]
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [corrected,coeffX_mul,Finset.sum_range_succ]
  ring

theorem upper_two (L : K[X]) (Q : Plane K) :
    let u := corrected L (coeffX Q)
    upper L (coeffX (Q^3)) 7 = 3*u 0^2*u 2 + 3*u 0*u 1^2 := by
  norm_num [upper,Finset.sum_range_succ,Nat.choose]
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [corrected,coeffX_mul,Finset.sum_range_succ]
  ring

theorem upper_three (L : K[X]) (Q : Plane K) :
    let u := corrected L (coeffX Q)
    upper L (coeffX (Q^3)) 6 = 3*u 0^2*u 3 + (6*u 0*u 1*u 2 + u 1^3) := by
  norm_num [upper,Finset.sum_range_succ,Nat.choose]
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [corrected,coeffX_mul,Finset.sum_range_succ]
  ring

theorem upper_four (L : K[X]) (Q : Plane K) :
    let u := corrected L (coeffX Q)
    upper L (coeffX (Q^3)) 5 = 3*u 0^2*u 4 + (6*u 0*u 1*u 3 + 3*u 0*u 2^2 + 3*u 1^2*u 2) := by
  norm_num [upper,Finset.sum_range_succ,Nat.choose]
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [corrected,coeffX_mul,Finset.sum_range_succ]
  ring

theorem upper_five (L : K[X]) (Q : Plane K) :
    let u := corrected L (coeffX Q)
    upper L (coeffX (Q^3)) 4 = 3*u 0^2*u 5 + (6*u 0*u 1*u 4 + 6*u 0*u 2*u 3 + 3*u 1^2*u 3 + 3*u 1*u 2^2) := by
  norm_num [upper,Finset.sum_range_succ,Nat.choose]
  rw [show Q^3 = Q*Q*Q by ring]
  norm_num [corrected,coeffX_mul,Finset.sum_range_succ]
  ring

end J2.TwentyFour396
