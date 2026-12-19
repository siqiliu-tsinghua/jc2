module

public import J2.ThreeEightyFour.AtlasMarked

/-! # The four coefficients of the folded relation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] {A D L f U V H e Z w c g R : K[X]} {p q m n : ℕ} {d t k u y b r i s : K}

section Readings

variable {T : Type*} [Mul T] [Add T] [Sub T]
  [OfNat T 2] [OfNat T 8] [OfNat T 16] [OfNat T 64] [OfNat T 128]
  [OfNat T 216] [OfNat T 432]

/-- Positive-degree coefficients after clearing the square of y. -/
def readings (u y b r v h c t d : T) (j : ℕ) : T :=
  let w := u*c+t
  let l := u*b+c
  let a₀ := 8*d*v*v+8*v*y*(h-t*u)-y*y*(t+216*u*u)
  let a₁ := 16*d*v+8*y*(h-t*u+v*(r-t))-432*y*y*u
  let a₂ := 8*d+8*y*(r-t)-216*y*y
  let b₀ := d*v*y+h*y*y
  let b₁ := d*y+r*y*y
  let z := v*h
  let m := h+v*r
  match j with
  | 1 => w*a₁+l*a₀+c*b₁+b*b₀-128*z*m-16*t*y*m-432*y*y*(u*r+h)
  | 2 => w*a₂+l*a₁+b*a₀+b*b₁-64*(m*m+2*z*r)-16*t*y*r-432*y*y*r
  | 3 => l*a₂+b*a₁-128*m*r
  | _ => b*a₂-64*r*r

end Readings

def samples (k u y b r : K) :=
  readings u y b r ((1-k)*y) (r₀ k u) (c₀ k) (offset k u) (rem₀ k u)

private theorem expand_readings (u y b r v h c t d : K) :
    let e := C v+X
    let g := C u+X
    let z := line c b
    let R := line h r
    let w := g*z+C t
    let a := readings u y b r v h c t d
    w*(8*C d*e^2+8*e*C y*(R-C t*g)-(C y)^2*(C t+216*g^2))+
      z*(C d*e*C y+R*(C y)^2)-64*e^2*R^2-16*e*R*C t*C y-
      (C y)^2*(432*g*R+27*C d) =
    C ((u*c+t)*(8*d*v^2+8*v*y*(h-t*u)-y^2*(t+216*u^2))+
        c*(d*v*y+h*y^2)-64*v^2*h^2-16*v*h*t*y-y^2*(432*u*h+27*d))+
      C (a 1)*X^1+C (a 2)*X^2+C (a 3)*X^3+C (a 4)*X^4 := by
  simp only [line,readings,map_add,map_mul,map_pow,map_sub,map_ofNat]
  ring

theorem Marked.samples_zero (m : Marked A D L f U V Z w k u y b r) (hy : y ≠ 0) :
    samples k u y b r 1 = 0 ∧ samples k u y b r 2 = 0 ∧
    samples k u y b r 3 = 0 ∧ samples k u y b r 4 = 0 := by
  have hc : C ((1-k)*y)+X = C y*line (1-k) y⁻¹ := by
    rw [line,mul_add,← mul_assoc,← map_mul,← map_mul,mul_inv_cancel₀ hy,map_one,one_mul,mul_comm y]
  have hr := m.relation
  rw [m.ww] at hr
  have ha := expand_readings u y b r ((1-k)*y) (r₀ k u) (c₀ k) (offset k u) (rem₀ k u)
  dsimp only at ha
  rw [hc] at ha
  have hz : C ((u*c₀ k+offset k u)*(8*rem₀ k u*((1-k)*y)^2+
      8*((1-k)*y)*y*(r₀ k u-offset k u*u)-y^2*(offset k u+216*u^2))+
      c₀ k*(rem₀ k u*((1-k)*y)*y+r₀ k u*y^2)-64*((1-k)*y)^2*(r₀ k u)^2-
      16*((1-k)*y)*r₀ k u*offset k u*y-y^2*(432*u*r₀ k u+27*rem₀ k u))+
      C (samples k u y b r 1)*X^1+C (samples k u y b r 2)*X^2+
      C (samples k u y b r 3)*X^3+C (samples k u y b r 4)*X^4 = 0 := by
    unfold samples
    rw [← ha]
    unfold foldedValue at hr
    linear_combination (C y)^2*hr
  refine ⟨?_,?_,?_,?_⟩
  · have hv := congrArg (fun q => coeff q 1) hz
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,
      zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 2) hz
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,
      zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 3) hz
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,
      zero_add,add_zero] at hv
    exact hv
  · have hv := congrArg (fun q => coeff q 4) hz
    norm_num only [coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_zero,ite_eq_left,ite_eq_right,
      zero_add,add_zero] at hv
    exact hv

end J2.ThreeEightyFour.Atlas
