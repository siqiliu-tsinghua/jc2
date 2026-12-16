module

public import J2.TwinFour.Control
public import J2.TwinFour.Axis

/-! # Projecting the cubic Jacobian source to the two components -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def rad := (2*x K-MvPolynomial.C q.drift)*q.F-
  2*MvPolynomial.C q.left*MvPolynomial.C q.right

theorem rad_eq : subst q.Z q.H q.rad = q.velocity := by
  simp only [rad,velocity,side,map_sub,map_mul,map_ofNat,subst_x,subst_C]

def evenPart (P B : Plane K) :=
  q.D*jac P B-(q.F*MvPolynomial.pderiv 0 P+q.rad*MvPolynomial.pderiv 1 P)*B

theorem derivative_R (P : Plane K) :
    jac (subst q.Z q.H P) q.R =
      -q.factor*subst q.Z q.H (q.F*MvPolynomial.pderiv 0 P+q.rad*MvPolynomial.pderiv 1 P) := by
  have ht : jac (subst q.Z q.H P) q.R =
      subst q.Z q.H (MvPolynomial.pderiv 0 P)*jac q.Z q.R+
        subst q.Z q.H (MvPolynomial.pderiv 1 P)*jac q.H q.R := by
    simp only [jac,pderiv_subst]
    ring
  rw [ht,jac_swap q.R q.H,q.jac_RH,q.jac_ZR,map_add,map_mul,map_mul,q.rad_eq,side]
  ring

theorem components (P A B : Plane K) :
    jac (subst q.Z q.H P) (form q.Z q.H q.R A B) =
    q.factor*form q.Z q.H q.R (q.evenPart P B) (jac P A) := by
  rw [form,jac_add_right,jac_mul_right,q.derivative_R,jac_subst,jac_subst,q.jac_ZH,
    form,evenPart,map_sub,map_mul,map_mul,← q.square]
  ring

theorem gap_eq : MvPolynomial.C q.gap*x K = q.v-q.u-MvPolynomial.C q.off := by
  simp only [gap,off,v,u,linear,map_sub]
  ring

theorem time [CharZero K] :
    ∃ a b c : K, a-b ≠ 0 ∧
      x K = (MvPolynomial.C a*q.side+MvPolynomial.C c)+q.R*MvPolynomial.C b := by
  let d := 2*q.gap*q.left*q.right
  have hd : d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) q.gap_ne) q.left_ne) q.right_ne
  refine ⟨(q.right-q.left)/d,-(q.right+q.left)/d,-(2*q.left*q.right*q.off)/d,?_,?_⟩
  · rw [← sub_div,show q.right-q.left - -(q.right+q.left) = 2*q.right by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) q.right_ne) hd
  apply mul_left_cancel₀ (show MvPolynomial.C d ≠ (0:Plane K) by simp [hd])
  have hm (s : K) : MvPolynomial.C d * MvPolynomial.C (s/d) = (MvPolynomial.C s : Plane K) := by
    rw [← map_mul,mul_div_cancel₀ _ hd]
  rw [mul_add,mul_add,← mul_assoc,hm,hm,mul_left_comm (MvPolynomial.C d) q.R,hm,side,q.sum,R]
  simp only [d,map_mul,map_add,map_sub,map_neg,map_ofNat]
  linear_combination 2*MvPolynomial.C q.left*MvPolynomial.C q.right*q.gap_eq

def affine (a c : K) := MvPolynomial.C a*q.F+MvPolynomial.C c

def evenSource (a b c J : K) :=
  MvPolynomial.C J*(q.affine a c^3+MvPolynomial.C (3*b^2)*q.affine a c*q.D)
def oddSource (a b c J : K) :=
  MvPolynomial.C J*(MvPolynomial.C (3*b)*q.affine a c^2+MvPolynomial.C (b^3)*q.D)

theorem cube_eq (h : x K = MvPolynomial.C a*q.side+MvPolynomial.C c+q.R*MvPolynomial.C b)
    (J : K) : MvPolynomial.C J*x K^3 =
    form q.Z q.H q.R (q.evenSource a b c J) (q.oddSource a b c J) := by
  conv_lhs => rw [h]
  simp only [form,evenSource,oddSource,affine,side,map_add,map_mul,map_pow,map_ofNat,
    subst_C,← q.square]
  ring

theorem project [CharZero K] (hj : J ≠ 0)
    (he : jac (subst q.Z q.H P) (form q.Z q.H q.R A B) = MvPolynomial.C J*x K^3) :
    ∃ a b c k : K, a-b ≠ 0 ∧ k ≠ 0 ∧ q.evenPart P B = q.evenSource a b c k ∧
      jac P A = q.oddSource a b c k := by
  obtain ⟨a,b,c,hab,ht⟩ := q.time
  let k := J/(-q.gap)
  have hn := neg_ne_zero.mpr q.gap_ne
  refine ⟨a,b,c,k,hab,div_ne_zero hj hn,?_⟩
  apply q.heavy_sheets.equal
  apply mul_left_cancel₀ q.factor_ne
  rw [← q.components,he,← q.cube_eq ht,factor,← mul_assoc,← map_mul,
    show -q.gap*k = J from mul_div_cancel₀ _ hn]

end Atlas

end J2.TwinFour
