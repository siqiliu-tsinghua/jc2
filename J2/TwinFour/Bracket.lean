module

public import J2.TwinFour.Compare
public import J2.Quintic.Shift

/-! # The coordinate brackets and the completed-square identity on the quadratic extension -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def factor : Plane K := MvPolynomial.C (-q.gap)
def side := subst q.Z q.H q.F
def velocity := (2*q.Z-MvPolynomial.C q.drift)*q.side-
  2*MvPolynomial.C q.left*MvPolynomial.C q.right

theorem factor_ne : q.factor ≠ 0 := by simp [factor,q.gap_ne]

theorem jac_uv : jac q.u q.v = q.factor := by
  simp [u,v,linear,factor,gap,jac,x,y]
  ring

theorem jac_ZR : jac q.Z q.R = -q.factor*q.side := by
  rw [side,q.sum,Z,R,jac_sub_right,jac_C_mul_right,jac_C_mul_right,
    jac_mul_left,jac_mul_left,jac_self,jac_self,jac_swap q.u q.v,q.jac_uv]
  ring

theorem jac_ZH : jac q.Z q.H = q.factor*q.R := by
  rw [H,jac_sub_right,jac_sub_right,jac_sub_right,jac_pow_right,
    jac_C_mul_right,jac_C_mul_right,jac_C_mul_right,jac_self,Z,R,
    jac_mul_left,jac_mul_left,jac_self,jac_self,jac_swap q.u q.v,q.jac_uv]
  ring

theorem jac_RH : jac q.R q.H = q.factor*q.velocity := by
  have h₁ : jac q.R q.u = MvPolynomial.C q.left*q.factor := by
    rw [R,jac_sub_left,jac_C_mul_left,jac_C_mul_left,jac_self,jac_swap q.u q.v,q.jac_uv]
    ring
  have h₂ : jac q.R q.v = MvPolynomial.C q.right*q.factor := by
    rw [R,jac_sub_left,jac_C_mul_left,jac_C_mul_left,jac_self,q.jac_uv]
    ring
  rw [H,jac_sub_right,jac_sub_right,jac_sub_right,jac_pow_right,jac_C_mul_right,
    jac_C_mul_right,jac_C_mul_right,jac_swap q.Z q.R,q.jac_ZR,h₁,h₂,velocity]
  norm_num
  ring

def val := value q.Z q.H

theorem constant (f : K[X]) : jac (q.val f) q.H = 0 := by
  rw [val,value,AlgHom.comp_apply,jac_subst_left,vertical_dx,map_zero,zero_mul]

def small (f g h r : K[X]) :=
  q.val f*q.Z^2+q.val g*q.Z+q.val h+q.R*q.val r

def slope (f g : K[X]) := (2*q.val f*q.Z+q.val g)*q.R

theorem small_jac (f g h r : K[X]) :
    jac (q.small f g h r) q.H = q.factor*(q.slope f g+q.velocity*q.val r) := by
  simp only [small,jac_add_left,jac_mul_left,q.constant,jac_pow_left,q.jac_ZH,q.jac_RH,slope]
  norm_num
  ring

theorem completed (f g h r : K[X]) :
    obstruction q.Z q.H q.R (Quartic.disc f g h) (4*f*r) =
    4*q.val f*q.small f g h r*q.R^2-q.slope f g^2 := by
  simp only [obstruction,Quartic.disc,small,slope,val,map_mul,map_sub,map_pow,map_ofNat]
  ring

def poly₂ (f g h : K[X]) := vertical f*x K^2+vertical g*x K+vertical h

theorem poly₂_eq (hp : Bound (axis 0) P 2) :
    P = poly₂ (coeffX P 2) (coeffX P 1) (border P) := by
  have he := Bound.expand_x (n := 2) hp
  simp [Finset.sum_range_succ] at he
  unfold poly₂
  linear_combination he

theorem constant_eq (hp : Bound (axis 0) P 0) : P = vertical (border P) := by
  simpa using Bound.expand_x (n := 0) hp

theorem small_eq (hp : Bound (axis 0) P 2) (hq : Bound (axis 0) Q 0) :
    form q.Z q.H q.R P Q =
      q.small (coeffX P 2) (coeffX P 1) (border P) (border Q) := by
  conv_lhs => rw [form,poly₂_eq hp,constant_eq hq]
  simp only [poly₂,map_add,map_mul,map_pow,subst_x,small,val,value,AlgHom.comp_apply]

end Atlas

end J2.TwinFour
