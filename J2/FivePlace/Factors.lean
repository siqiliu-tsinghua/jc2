module

public import J2.MomentLimit.Clear
public import J2.Moment.LinearCutoff
public import J2.Approx.Reverse

/-! # Linear and quadratic corrections to the moments of a common arc -/

@[expose] public section
noncomputable section
namespace J2.FivePlace
open Polynomial Residue Moment Light Poles

variable {K : Type*} [Field K] {p : Polynomial K} {j : ℕ}

theorem box_y (K : Type*) [Field K] (j : ℕ) : Box ((y K)^j) 0 j :=
  ⟨((bound_y _ _).pow j).mono (by simp [axis]),bound_y_pow _ _⟩

theorem linear_depth (h : p.coeff 1 = 0) :
    Deep 3 2 (translateY p (Moment.turn 1 0 (Moment.linear (p.eval 0)))) := by
  have hd : X^2 ∣ p-C (p.eval 0) := X_pow_dvd_iff.mpr fun i hi => by
    interval_cases i <;> simp [coeff_zero_eq_eval_zero,h]
  have hv := map_dvd along hd
  rw [map_pow,along_X] at hv
  rw [turn_linear,translateY,map_sub,subst_y,subst_C,add_sub_assoc,← along_C,← map_sub]
  exact Deep.add ((show Deep 3 3 (y K) from bound_y _ _).mono (by decide))
    (((x_deep 3).pow 2).dvd hv)

/-- The fourth moment needs the quadratic correction from the same arc.
Its border remains the monomial Y⁴. -/
def quartic (p : Polynomial K) :=
  Moment.linear (p.eval 0)*y K^4-MvPolynomial.C (p.coeff 2)*x K*y K^2

theorem quartic_border (p : Polynomial K) : border (quartic p) = X^4 := by
  simp [quartic,Moment.linear]

theorem quartic_box (p : Polynomial K) : Box (quartic p) 1 4 := by
  have hx : Box (MvPolynomial.C (p.coeff 2)*x K) 1 0 :=
    ⟨(bound_x _ _).C_mul _,(bound_x _ _).C_mul _⟩
  have hu := (linear_box (p.eval 0)).mul (box_y K 4)
  have hv := hx.mul (box_y K 2)
  exact ⟨hu.left.sub hv.left,hu.right.sub (hv.right.mono (by decide))⟩

theorem quartic_depth (h : p.coeff 1 = 0) :
    Deep 3 3 (translateY p (Moment.turn 1 4 (quartic p))) := by
  have hd : X^3 ∣ p-C (p.eval 0)-C (p.coeff 2)*X^2 := X_pow_dvd_iff.mpr fun i hi => by
    interval_cases i <;> simp [coeff_zero_eq_eval_zero,h,coeff_C_mul]
  have hv := map_dvd along hd
  rw [map_pow,along_X] at hv
  have he : Moment.turn 1 4 (MvPolynomial.C (p.coeff 2)*x K*y K^2) =
      MvPolynomial.C (p.coeff 2)*x K^2 := by
    rw [show MvPolynomial.C (p.coeff 2)*x K*y K^2 =
      MvPolynomial.monomial (idx 1 2) (p.coeff 2) by simp [monomial_pair,mul_assoc],Moment.turn_monomial]
    simp [monomial_pair]
  rw [quartic,map_sub,he,(linear_box (p.eval 0)).turn_mul (box_y K 4),turn_y,turn_linear,
    pow_zero,mul_one,translateY,map_sub,map_sub,subst_y,subst_C,map_mul,map_pow,subst_x,subst_C]
  have hh := ((x_deep (K := K) 3).pow 3).dvd hv
  rw [map_sub,map_sub,along_C,map_mul,along_C,map_pow,along_X] at hh
  rw [add_sub_assoc,add_sub_assoc]
  exact Deep.add (show Deep 3 3 (y K) from bound_y _ _) hh

end J2.FivePlace
