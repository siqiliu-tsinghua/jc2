module

public import J2.Five399.Rows

/-! # Eliminating the two possible quadratic factors -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K]

theorem double_root (h : Rows u v w 0 t e 1)
    (ha : u^4-4*u^2*v+2*v^2-2*w*(u^3-3*u*v)+w^2*(u^2-2*v) = 0)
    (hv : v ≠ 0) : False := by
  have ht : t = -8*u/7+w/7 := by
    linear_combination -h.row0/7
  subst t
  have he : e = 4*u^2/49-8*u*w/49+8*v/7+4*w^2/49 := by
    linear_combination -h.row1/14
  subst e
  apply pow_ne_zero 3 hv
  linear_combination
    (-(280*u^2*w+361*u*v+455*u*w^2-592*v*w)/2880)*h.row2 +
    (-(80*u^2-160*u*w-357*v+325*w^2)/960)*h.row3 +
    ((9*v+35*w^2)/120)*ha

theorem simple_pair (h : Rows u v w z t 0 4)
    (ha : u^4-4*u^2*v+2*v^2-w*(u^3-3*u*v)+z*(u^2-2*v) = 0)
    (hv : v ≠ 0) : False := by
  have ht : t = -8*u/7+4*w/7 := by
    linear_combination -h.row0/7
  subst t
  have hz : z = u^2/7-8*u*w/7+2*v+11*w^2/14 := by
    linear_combination -h.row1/8
  subst z
  apply pow_ne_zero 3 hv
  linear_combination
    ((902*u^3-91*u^2*w-2006*u*v-187*u*w^2+368*v*w)/1920)*h.row2 +
    ((1678*u^2+737*u*w-2254*v-935*w^2)/4480)*h.row3 +
    (-(354*u^2-1705*u*w+2534*v+715*w^2)/560)*ha

end J2.Five399
