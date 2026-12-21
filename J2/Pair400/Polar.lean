module

public import J2.Pair400.Mirrored
public import J2.TwoTwenty.Rows

/-! # 重排后两行的对数雅可比关系 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

def ordinate (r : ℕ) (P : Plane K) := r*P-y K*pderiv 1 P

def polar (P Q : Plane K) := ordinate 3 P*radial 20 Q-radial 15 P*ordinate 4 Q

theorem dx_warp (P : Plane K) :
    x K*pderiv 0 (warp P) = warp (x K*pderiv 0 P) := by
  simp [warp,pderiv_subst,x,y]
  ring

theorem dy_warp (P : Plane K) :
    warp (y K*pderiv 1 P) = y K*pderiv 1 (warp P)-2*(x K*pderiv 0 (warp P)) := by
  simp [warp,pderiv_subst,x,y]
  ring

theorem Band.rad (h : Band r P) (E : ℤ) :
    warp (radial E P) = y K^(9*r)*radial E (bend r P) := by
  rw [radial,map_sub,map_mul,map_intCast,← dx_warp,h.warp_eq,radial,pderiv_mul,
    show pderiv 0 (y K^(9*r)) = 0 by simp [y]]
  ring

theorem EulerY (k : ℕ) (P : Plane K) :
    y K*pderiv 1 (y K^k*P) = y K^k*(k*P+y K*pderiv 1 P) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,show pderiv 1 (y K) = 1 by simp [y],
      Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem Band.vert (h : Band r P) :
    warp (y K*pderiv 1 P) = y K^(9*r)*
      (2*radial (↑(5*r:ℕ)) (bend r P)-ordinate r (bend r P)) := by
  rw [dy_warp,h.warp_eq,EulerY,pderiv_mul,show pderiv 0 (y K^(9*r)) = 0 by simp [y],radial,ordinate]
  push_cast
  ring

theorem Band.source (h : Band 3 P) (k : Band 4 Q)
    (he : localJac 15 20 P Q = MvPolynomial.C J*x K^31*(1-x K)^7) :
    polar (bend 3 P) (bend 4 Q) = MvPolynomial.C J*x K^31*(1-x K*y K^2)^7 := by
  have hh := congrArg (fun P => warp (y K*P)) he
  change warp (y K*localJac 15 20 P Q) = _ at hh
  rw [localJac,mul_sub,mul_left_comm,← mul_assoc (y K) (pderiv 1 P),map_sub,map_mul,
    map_mul warp _ (radial 20 Q),
    h.rad,k.rad,h.vert,k.vert] at hh
  have ht : warp (y K*(MvPolynomial.C J*x K^31*(1-x K)^7)) =
      y K^63*(MvPolynomial.C J*x K^31*(1-x K*y K^2)^7) := by
    simp only [warp,map_mul,map_sub,map_pow,subst_C,subst_x,subst_y,map_one]
    ring
  rw [ht] at hh
  apply mul_left_cancel₀ (pow_ne_zero 63 (X_ne_zero (1:Fin 2) : y K ≠ 0))
  rw [← hh,polar]
  norm_num
  ring

theorem slice_ordinate (r j : ℕ) (P : Plane K) :
    slice (ordinate r P) j = ((r:K[X])-j)*slice P j := by
  rw [ordinate,slice_sub,slice_nat]
  cases j with
  | zero =>
    rw [slice_mul,Finset.sum_range_one,show slice (y K) 0 = 0 by
      simpa using slice_y_pow (K := K) 1 0]
    simp
  | succ j =>
    rw [slice_y_mul,slice_dy,Nat.cast_add,Nat.cast_one]
    ring

theorem polar_rows (P Q : Plane K) (i : ℕ) :
    slice (polar P Q) i = ∑ j ∈ Finset.range (i+1),
      TwoTwenty.pair 3 4 j (i-j) (slice P j) (slice Q (i-j)) := by
  rw [polar,slice_sub,slice_mul,slice_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [slice_ordinate,slice_ordinate,slice_radial,slice_radial,TwoTwenty.pair,GD.radial,GD.radial]
  norm_num
  ring

end J2.Pair400
