module

public import J2.ElevenAdic.Normalize

/-! # The centered angular equation and its constant and linear constraints -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

def shift {R : Type*} [CommRing R] (f : R[X]) := f.comp (X-1)

theorem shift_bound {R : Type*} [CommRing R] (f : R[X]) :
    (shift f).natDegree ≤ f.natDegree := by
  rw [shift]
  have he : (X-1:R[X]).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans (max_le natDegree_X_le (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ he).trans (by simp))

theorem shift_map {F : Polynomial O} (hf : F.map red = Good.linear 1^j) :
    (shift F).map red = X^j := by
  rw [shift,map_comp,hf,Polynomial.map_sub,map_X,Polynomial.map_one]
  simp [Good.linear,add_comp,pow_comp]

theorem shift_angle (s : Normal O j k) :
    5*derivative (shift s.f)*shift s.g - 3*shift s.f*derivative (shift s.g) =
      C (29*s.J)*(X-1)^28 := by
  have hh := congrArg (compRingHom (X-1)) s.angle
  rw [map_sub,map_mul,map_mul,map_mul,map_mul,map_mul,map_pow,map_ofNat,map_ofNat] at hh
  simp only [coe_compRingHom,C_comp,X_comp] at hh
  simp only [shift,derivative_comp,map_sub,derivative_X,derivative_one,sub_zero,one_mul]
  exact hh

theorem pivot (F : Polynomial O) (h : F.map red = Good.linear 1^j) :
    red ((shift F).coeff i) = if i = j then 1 else 0 := by
  rw [← coeff_map,shift_map h,coeff_X_pow]

theorem restore {R : Type*} [CommRing R] (f : R[X]) : (shift f).comp (1+X) = f := by
  rw [shift,comp_assoc,sub_comp,X_comp,one_comp,add_sub_cancel_left,comp_X]

theorem shift_value {R : Type*} [CommRing R] (f : R[X]) :
    (shift f).eval 1 = f.coeff 0 := by
  rw [shift,eval_comp,eval_sub,eval_X,eval_one,sub_self,coeff_zero_eq_eval_zero]

theorem shift_slope {R : Type*} [CommRing R] (f : R[X]) :
    (derivative (shift f)).eval 1 = f.coeff 1 := by
  rw [shift,derivative_comp,map_sub,derivative_X,derivative_one,sub_zero,one_mul,
    eval_comp,eval_sub,eval_X,eval_one,sub_self,← coeff_zero_eq_eval_zero,coeff_derivative]
  simp

end J2.ElevenAdic
