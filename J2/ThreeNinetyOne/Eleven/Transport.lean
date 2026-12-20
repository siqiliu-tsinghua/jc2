module

public import J2.ThreeNinetyOne.Eleven.First

/-! # Transport of the bracket by the first variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def flux (k : ℕ) (u v : K) (f : K[X]) :=
  drift 54 k u v f + 8*C v*X*f

set_option maxHeartbeats 1200000 in
theorem transport (i j : ℕ) (u v : K) (f g : K[X]) :
    pair i (j+1) (drift 24 (i+1) u v f) g + pair (i+1) j f (drift 30 (j+1) u v g) =
    flux (i+j+1) u v (pair (i+1) (j+1) f g) := by
  simp only [flux,pair,drift,GD.radial,derivative_add,derivative_sub,derivative_mul,
    derivative_one,derivative_X,derivative_C,derivative_natCast,derivative_ofNat,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,zero_mul,mul_zero,add_zero,zero_add]
  ring

theorem flux_top (u v J : K) : flux 8 u v (C J*X^49) = 0 := by
  norm_num [flux,drift,GD.radial,derivative_mul,derivative_pow,map_ofNat]
  ring

theorem lower_top (h : GD.theta 5 4 f g = C (-J)*X^49) :
    pair 4 5 f g = C J*X^49 := by
  norm_num [pair,GD.theta] at h ⊢
  linear_combination -h

theorem first_null (h : pair 4 5 f g = C J*X^49) (u v : K) :
    pair 3 5 (drift 24 4 u v f) g + pair 4 4 f (drift 30 5 u v g) = 0 := by
  rw [transport 3 4,h,flux_top]

theorem double_null (h : pair 4 5 f g = C J*X^49)
    (ha : a = drift 24 4 u v f) (hb : b = drift 30 5 u v g) :
    pair 2 5 (drift 24 3 u v a) g + 2*pair 3 4 a b +
      pair 4 3 f (drift 30 4 u v b) = 0 := by
  have he := first_null h u v
  rw [← ha,← hb] at he
  have ht := transport 2 4 u v a g
  have hs := transport 3 3 u v f b
  rw [← hb] at ht
  rw [← ha] at hs
  have hi : flux 7 u v (pair 3 5 a g) + flux 7 u v (pair 4 4 f b) = 0 := by
    rw [eq_neg_of_add_eq_zero_left he]
    simp [flux,drift,GD.radial]
    ring
  linear_combination ht+hs+hi

end J2.ThreeNinetyOne.Eleven
