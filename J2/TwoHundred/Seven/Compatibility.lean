module

public import J2.TwoHundred.Seven.Residual
public import J2.TwoHundred.Seven.Minor

/-! # Four coefficients of the light end give a vanishing determinant -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.TwoHundred.Seven

variable {K : Type*} [Field K] [CharZero K] {f g p q t u : Polynomial K}
  {d c b κ r l : K}

theorem Model.light_rows (h : Model f g p q t u d c b κ) (hs : First f g p q r l)
    (hf : f.coeff 0 = 1) (i : ℕ) (hi : i < 4) :
    49*(corrected r f t).coeff i =
      (294*c-105*d^2)*level f i + d^2*shift f i := by
  obtain ⟨hr,hb,_⟩ := h.constants hs
  rw [hf,mul_one] at hb
  rw [corrected,← map_pow,coeff_sub,coeff_C_mul,coeff_ofNat_mul,quadratic_coeff,
    show r = -6*d/7 by linear_combination hr/7]
  interval_cases i <;>
    simp only [level,shift,h.test.t0,h.test.t1,h.test.t2,h.test.t3,
      hs.coefficient,show r = -6*d/7 by linear_combination hr/7,
      show b = d*f.coeff 1/21 by linear_combination hb/21,hf] <;>
    push_cast <;> ring

theorem Model.compatibility (h : Model f g p q t u d c b κ) (hf : f.coeff 0 = 1) :
    ∃ H, GD.Jet 5 3 12 f H ∧ H.natDegree ≤ 11 ∧ delta f H = 0 := by
  obtain ⟨r,l,hs⟩ := h.variation
  obtain ⟨H,a,hj,hh,he⟩ := h.rows hs hf
  refine ⟨H,hj,by omega,?_⟩
  apply (mul_eq_zero.mp (det4_relation (A := tangent f) (B := level f)
    (D := shift f) (T := tail f H) (a := (4410:K)) (b := 55*(294*c-105*d^2))
    (d := 55*d^2) (t := -49*a) ?_)).resolve_left (by norm_num)
  intro i hi
  rw [tangent,tail,euler_eq]
  linear_combination 49*he i+55*h.light_rows hs hf i hi

end J2.TwoHundred.Seven
