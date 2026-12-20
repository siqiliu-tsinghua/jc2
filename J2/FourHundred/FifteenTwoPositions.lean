module

public import J2.FourHundred.FifteenTwoSplit
public import J2.FourHundred.FifteenTwoCarry
public import J2.FourHundred.FifteenTwoShape

/-! # The scale and translation factor on the inner and outer orbits -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {α β δ : K}

def scale (α β d : K) := (α*d^6)^3/(β*d^15)
def offset (δ z : K) := 60*z^3 / slope δ z

omit [IsAlgClosed K] in
theorem outside (hd : δ ≠ 0) (hz : z^4 = δ) :
    scale α β (slope δ z) = -64*scale α β (slope δ 0) ∧
    11-5*(z*offset δ z) = -64 := by
  have he : slope δ z = 4*δ := by rw [slope,hz]; ring
  have hf : slope δ 0 = -δ := by simp [slope]
  constructor
  · rw [he,hf,scale,scale]
    by_cases hb : β = 0
    · simp [hb]
    field_simp
    ring
  · rw [offset,he]
    field_simp
    linear_combination -300 * hz

omit [IsAlgClosed K] in
theorem coefficients (hd : δ ≠ 0) (hf : f = base δ^3) (hz : f.IsRoot z)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^5) :
    (border (center z P)).coeff 6 = α*slope δ z^6 ∧
    (border (center z Q)).coeff 15 = β*slope δ z^15 ∧
    (border (center z P)).coeff 7 = α*slope δ z^6*offset δ z := by
  obtain ⟨H,he,h₀,h₁⟩ := translate_base hd hf hz
  have hn := (roots hd hf hz).2
  have h6 : (H^6).coeff 1 = 6*slope δ z^5*(10*z^3) := by
    have hh := coeff_derivative (H^6) 0
    rw [derivative_pow,coeff_zero_eq_eval_zero,eval_mul,eval_mul,eval_pow,
      ← coeff_zero_eq_eval_zero H,h₀,← coeff_zero_eq_eval_zero (derivative H),coeff_derivative] at hh
    simpa [h₁] using hh.symm
  have hp' : border (center z P) = C α*(X^6*H^6) := by
    rw [border_center,hp,hf,mul_comp,C_comp,← pow_mul,pow_comp,he,mul_pow]
  have hq' : border (center z Q) = C β*(X^15*H^15) := by
    rw [border_center,hq,hf,mul_comp,C_comp,← pow_mul,pow_comp,he,mul_pow]
  rw [hp',hq',coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul _ 6 0,
    coeff_X_pow_mul _ 15 0,coeff_X_pow_mul _ 6 1,h6]
  simp only [coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero H,h₀,
    true_and,offset]
  field_simp
  ring

theorem at_root (hd : δ ≠ 0) (hf : f = base δ^3) (hz : f.IsRoot z)
    (ha : α ≠ 0) (hb : β ≠ 0) (hj : J ≠ 0)
    (hp : border P = C α*f^2) (hq : border Q = C β*f^5)
    (he : localJac 10 25 P Q = MvPolynomial.C J*x K^28)
    (hc : Chart (center z P) (center z Q) 2 5 5 7 3)
    (ht : Value ((center z P)^2) (center z Q) 12 128 7 w)
    (hv : Value ((center z P)^2) (center z (y K*Q)) 12 128 7 v) :
    ∃ m : K, 25*(scale α β (slope δ z))^3*m^4 = -5*J/4 ∧
      11*v = (11-5*(z*offset δ z))*m := by
  have hn := (roots hd hf hz).2
  obtain ⟨p,q,r⟩ := coefficients hd hf hz hp hq
  have e : localJac 10 25 (center z P) (center z Q) = MvPolynomial.C J*x K^28 := by
    rw [center,localJac_subst_y,he,map_mul,subst_C,map_pow,subst_x]
    simp [y]
  obtain ⟨_,_,t⟩ := point hc e hj p q (mul_ne_zero ha (pow_ne_zero _ hn))
    (mul_ne_zero hb (pow_ne_zero _ hn)) r
  apply t.read hc ht
  simpa only [center,map_mul,subst_y] using hv

end J2.FourHundred.FifteenTwo
