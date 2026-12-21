module

public import J2.Pair400.Middle

/-! # 三次幂展开的七行与换端关系 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open GD
variable {D A B L M : K[X]} {W : Plane K}
local notation "MC" => MvPolynomial.C

def core (A B L : K[X]) := along A+along B*y K+along (X*L)*y K^2

def model (c : K) (A B L : K[X]) := MC c*(core A B L)^3

theorem core_border (ha : A.eval 0 = a) (hb : B.eval 0 = 1) (L : K[X]) :
    border (core A B L) = X+C a := by
  simp [core,border_along,ha,hb,add_comm]

theorem cube_rows (c : K) (A B L : K[X]) (j : ℕ) :
    slice (model c A B L) j = C c*(
      (A^3)*(if j = 0 then 1 else 0)+
      (3*A^2*B)*(if j = 1 then 1 else 0)+
      (3*A*B^2+3*X*A^2*L)*(if j = 2 then 1 else 0)+
      (middle A B L)*(if j = 3 then 1 else 0)+
      (X*(3*L*B^2+3*X*L^2*A))*(if j = 4 then 1 else 0)+
      (X^2*(3*L^2*B))*(if j = 5 then 1 else 0)+
      (X^3*L^3)*(if j = 6 then 1 else 0)) := by
  have he : core A B L^3 =
      along (A^3)*y K^0+
      along (3*A^2*B)*y K^1+
      along (3*A*B^2+3*X*A^2*L)*y K^2+
      along (middle A B L)*y K^3+
      along (X*(3*L*B^2+3*X*L^2*A))*y K^4+
      along (X^2*(3*L^2*B))*y K^5+
      along (X^3*L^3)*y K^6 := by
    simp only [core,middle,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [model,he,slice_scale]
  simp only [slice_add,slice_along_mul,slice_y_pow,eq_comm]

theorem cube_high (c : K) (A B L : K[X]) (hj : 6 < j) :
    slice (model c A B L) j = 0 := by
  rw [cube_rows]
  simp [show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,
    show j ≠ 3 by omega,show j ≠ 4 by omega,show j ≠ 5 by omega,hj.ne']

theorem cube_mirror (c : K) (A B L : K[X]) (hj : j < 3) :
    slice (model c A B L) (6-j) = X^(3-j)*slice (model c L B A) j := by
  interval_cases j <;> norm_num [cube_rows] <;> ring

theorem cube_mid (c : K) (A B L : K[X]) :
    slice (model c A B L) 3 = C c*middle A B L := by norm_num [cube_rows]
end J2.Pair400
