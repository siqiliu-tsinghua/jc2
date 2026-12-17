module

public import J2.Mother26.Reduction

/-! # Two further divisions and the first contribution from the common index -/

@[expose] public section
noncomputable section
namespace J2.Mother26
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T R U D E B L : Plane K} {f : Polynomial K}
    {a b d l J : K}

def offset (D : Plane K) (l : K) := D-4*(x K^13*C l)

structure Minors (P Q T R U D E B L : Plane K) (f : Polynomial K) (a b d l J : K) : Prop
    extends Reduction P Q T R U D E f a b d l J where
  bRim : Rim 12 B d
  lRim : Rim 11 L d
  fifth : 6*(T*offset D l)+R*U = x K^17*B
  sixth : 18*(R*offset D l)+U^2 = x K^17*L
  cross : T*L = 3*R*B+U*D
  sourceRow : 8*T*B+64*R*D+3*U^2-192*x K^13*C l*R = 192*x K^4*E

namespace Reduction
variable (h : Reduction P Q T R U D E f a b d l J)
include h

theorem join : 8*T*(6*(T*offset D l)+R*U) =
    x K^17*(192*x K^4*E-64*R*D-3*U^2+192*x K^13*C l*R) := by
  have he := h.relation
  rw [h.sq] at he
  unfold offset
  linear_combination 3*he+8*R*h.fourth

theorem nextRow (hb : 6*(T*offset D l)+R*U = x K^17*B) :
    T*(18*(R*offset D l)+U^2) = x K^17*(3*R*B+U*D) := by
  linear_combination 3*R*hb+U*h.fourth

theorem minors [CharZero K] : ∃ B L, Minors P Q T R U D E B L f a b d l J := by
  have ht : border T ≠ 0 := h.leading.trans_ne h.monic.ne_zero
  have hu : border (8*T) ≠ 0 := by
    rw [map_mul,map_ofNat]; exact mul_ne_zero (by norm_num) ht
  have hi := h.join
  obtain ⟨B,hb⟩ := x_pow_cancel hu (show x K^17 ∣ _ from ⟨_,hi⟩)
  have hj := h.nextRow hb
  obtain ⟨L,hl⟩ := x_pow_cancel ht (show x K^17 ∣ _ from ⟨_,hj⟩)
  have hv : Rim 13 (offset D l) d := h.dRim.sub
    (multiple (by rw [mul_comm]; exact (Rim.x_power 13 d).C_mul l) 4)
  have hn := pow_ne_zero 17 (show x K ≠ 0 from X_ne_zero _)
  refine ⟨_,_,h,?_,?_,hb,hl,?_,?_⟩
  · have hh : Rim 29 (6*(T*offset D l)+R*U) d :=
      (multiple (h.tRim.mul hv) 6).add (h.rRim.mul h.uRim)
    rw [hb] at hh
    exact DoubleRim.unpad hh rfl
  · have hh : Rim 28 (18*(R*offset D l)+U^2) d :=
      (multiple (h.rRim.mul hv) 18).add (h.uRim.power 2)
    rw [hl] at hh
    exact DoubleRim.unpad hh rfl
  · rw [hl,mul_left_comm] at hj
    exact mul_left_cancel₀ hn hj
  rw [hb,mul_left_comm] at hi
  linear_combination mul_left_cancel₀ hn hi

end Reduction

namespace Minors
variable (h : Minors P Q T R U D E B L f a b d l J)
include h

theorem leading_rows [CharZero K] :
    f*border U = 3*(border R)^2 ∧
    2*f^2*border D = -(border R)^3 ∧
    8*f^3*border B = 5*(border R)^4 ∧
    8*f^4*border L = 3*(border R)^5 := by
  have hu := congrArg border h.fourth
  have hd := congrArg border h.fifth
  have hb := congrArg border h.sourceRow
  have hl := congrArg border h.cross
  simp only [offset,map_sub,map_mul,map_pow,map_ofNat,map_add,border_x,h.leading,
    zero_pow (by decide : 17 ≠ 0),zero_pow (by decide : 13 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    zero_mul,mul_zero,sub_zero] at hu hd hb hl
  have hu' := sub_eq_zero.mp hu
  have hd' : 6*f^2*border D = -(3*(border R)^3) := by
    linear_combination f*hd-border R*hu'
  have hd'' : 2*f^2*border D = -(border R)^3 := by
    apply mul_left_cancel₀ (by norm_num : (3:Polynomial K) ≠ 0)
    linear_combination hd'
  have hb' : 8*f^3*border B = 5*(border R)^4 := by
    linear_combination f^2*hb-32*border R*hd''-3*(f*border U+3*(border R)^2)*hu'
  refine ⟨hu',hd'',hb',?_⟩
  linear_combination 8*f^3*hl+3*border R*hb'+4*f*border U*hd''-4*(border R)^3*hu'

theorem nonzero [CharZero K] :
    border U ≠ 0 ∧ border D ≠ 0 ∧ border B ≠ 0 ∧ border L ≠ 0 := by
  obtain ⟨hu,hd,hb,hl⟩ := h.leading_rows
  have hn : border R ≠ 0 := fun hz => (by have := h.rDeg; simp [hz] at this)
  exact ⟨right_ne_zero_of_mul (hu.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))),
    right_ne_zero_of_mul (hd.trans_ne (neg_ne_zero.mpr (pow_ne_zero _ hn))),
    right_ne_zero_of_mul (hb.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))),
    right_ne_zero_of_mul (hl.trans_ne (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))⟩

end Minors

end J2.Mother26
