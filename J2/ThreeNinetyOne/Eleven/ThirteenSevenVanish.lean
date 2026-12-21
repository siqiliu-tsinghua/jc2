module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenResidual

/-! # Eliminating the two squares and the reciprocal of the third multiplier -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Seven

variable {ξ : Point K} {R : K}

namespace Residual

variable [CharP K 7] (res : Residual ξ R u v z)

include res

theorem squares : ξ.a = 0 ∧ ξ.b = 0 := by
  have ha := res.sqA
  norm_num [Form.value,Form.squareA,Form.beta,mix,coeffs,Point.value,res.t] at ha
  have ha' := ha.resolve_left (char_ne 2 (by decide))
  have hb := res.sqB
  norm_num [Form.value,Form.squareB,Form.beta,mix,coeffs,Point.value,ha'] at hb
  exact ⟨ha',hb.resolve_left (char_ne 3 (by decide))⟩

theorem first_coord (hp : ξ.s*R = 0) : ξ.s = 0 := by
  rcases mul_eq_zero.mp hp with he|he
  · exact he
  have hr := res.rise_eq
  norm_num [rise,coeffs,Point.value,res.j,res.k,he] at hr
  exact hr.resolve_left (char_ne 2 (by decide))

omit res in
theorem left_factors (v : K) : Form.first.alpha 0 v 0 = 0 ∧ Form.second.alpha 0 v 0 = v^3 := by
  have res₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  norm_num [Form.alpha,mix,Form.first,Form.second]
  linear_combination v^3*res₇

omit res in
theorem right_factors (u z : K) :
    Form.first.alpha u (2*u) z = -u^3 ∧ Form.second.alpha u (2*u) z = 0 := by
  have res₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  norm_num [Form.alpha,mix,Form.first,Form.second]
  constructor
  · linear_combination (u^3+4*u*z)*res₇
  linear_combination -4*u*z*res₇

theorem left (hu : u = 0) (hv : v ≠ 0) (hz : z = 0) : ξ.s = 0 ∧ R = 0 := by
  subst u z
  have hf := left_factors v
  have he := res.second
  rw [hf.2] at he
  have hs := res.first_coord ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hv))
  refine ⟨hs,?_⟩
  have hc := res.cross
  rw [hf.1,hf.2,mul_zero] at hc
  have hr := (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hv)
  obtain ⟨ha,hb⟩ := res.squares
  have res₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have hval : Form.first.value ξ R 0 v 0 = R^2*v^6 := by
    norm_num [Form.value,Form.beta,Form.first,mix,coeffs,Point.value,ha,hb,res.t,hs,
      res.j,res.k,jValue,kValue]
    linear_combination 5*R^2*v^6*res₇
  rw [hval] at hr
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ hv))

theorem right (hu : u ≠ 0) (hv : v = 2*u) (hz : z^2 = u^2*z+u^4) :
    ξ.s = 0 ∧ R = 0 := by
  subst v
  have hf := right_factors u z
  have he := res.first
  rw [hf.1] at he
  have hn := neg_ne_zero.mpr (pow_ne_zero 3 hu)
  have hs := res.first_coord ((mul_eq_zero.mp he).resolve_right hn)
  refine ⟨hs,?_⟩
  have hc := res.cross
  rw [hf.2,hf.1,mul_zero] at hc
  have hr := (mul_eq_zero.mp hc.symm).resolve_right hn
  obtain ⟨ha,hb⟩ := res.squares
  have res₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have hj : jValue u (2*u) z = -u^3 := by
    unfold jValue
    linear_combination 5*u^3*res₇
  have hk : kValue u (2*u) z = 3*u^3 := by
    unfold kValue
    linear_combination 2*u^3*res₇
  have hval : Form.second.value ξ R u (2*u) z = R^2*(2*u^4*(u^2+z)) := by
    norm_num [Form.value,Form.beta,Form.second,mix,coeffs,Point.value,ha,hb,res.t,hs,
      res.j,res.k,hj,hk]
    linear_combination (-ξ.c*R*u^3-5*R^2*u^6-10*R^2*u^4*z)*res₇
  rw [hval] at hr
  have hq : u^2+z ≠ 0 := by
    intro hx
    exact pow_ne_zero 4 hu (by linear_combination hz+(2*u^2-z)*hx)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_right
    (mul_ne_zero (mul_ne_zero (char_ne 2 (by decide)) (pow_ne_zero _ hu)) hq))

theorem vanish (ho : Off u v z) :
    ξ.s = 0 ∧ ξ.t = 0 ∧ ξ.a = 0 ∧ ξ.b = 0 ∧ ξ.j = 0 ∧ ξ.k = 0 ∧ R = 0 := by
  have hs : ξ.s = 0 ∧ R = 0 := by
    rcases ho with ⟨hu,hv,hz⟩|⟨hu,hv,_,hz⟩
    · exact res.left hu hv hz
    exact res.right hu hv hz
  exact ⟨hs.1,res.t,res.squares.1,res.squares.2,by rw [res.j,hs.2,zero_mul],
    by rw [res.k,hs.2,zero_mul],hs.2⟩

end Residual
end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
