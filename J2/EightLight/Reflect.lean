module

public import J2.EightLight.Rows

/-! # Reciprocal endpoint phases -/

@[expose] public section
noncomputable section
namespace J2.EightLight

variable {K : Type*} [Field K]
    {q a b c d e f g z h i j k l u : K}

/-- Reverse both coefficient lists and divide by their endpoint values. -/
theorem Rows.reverse (v : Rows q a b c d e f g z h i j k l u) :
    Rows q (u*g) (u*f) (u*e) (u*d) (u*c) (u*b) (u*a) u
      (-(z*l)) (-(z*k)) (-(z*j)) (-(z*i)) (-(z*h)) z := by
  constructor
  · linear_combination v.eq13
  · linear_combination v.eq12 + (-9*g*l)*v.last
  · linear_combination v.eq11 + (-8*f*l-6*g*k)*v.last
  · linear_combination v.eq10 + (-7*e*l-5*f*k-3*g*j)*v.last
  · linear_combination v.eq9 + (-6*d*l-4*e*k-2*f*j)*v.last
  · linear_combination v.eq8 + (-5*c*l*q^2-3*d*k-e*j+f*i*q^2+3*g*h*q^4)*v.last
  · linear_combination v.eq7 + (-4*b*l*q^2-2*c*k+2*e*i+4*f*h*q^2+6*g*q^4)*v.last
  · linear_combination v.eq6 + (-3*a*l*q^4-b*k*q^2+c*j+3*d*i+5*e*h*q^2+7*f*q^4)*v.last
  · linear_combination v.eq5 + (-2*l*q^4+2*b*j+4*c*i+6*d*h+8*e*q^2)*v.last
  · linear_combination v.eq4 + (k*q^2+3*a*j+5*b*i+7*c*h+9*d)*v.last
  · linear_combination v.eq3 + (4*j+6*a*i+8*b*h+10*c)*v.last
  · linear_combination v.eq2 + (7*i+9*a*h+11*b)*v.last
  · linear_combination v.eq1 + (10*h+12*a)*v.last
  exact (mul_comm _ _).trans v.last

def flip (z u : K) (p : Fin 13 → K) : Fin 13 → K :=
  ![p 0,u*p 7,u*p 6,u*p 5,u*p 4,u*p 3,u*p 2,u*p 1,
    -(z*p 12),-(z*p 11),-(z*p 10),-(z*p 9),-(z*p 8)]

def Valid (p : Fin 13 → K) (z u : K) : Prop :=
  Rows (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) z
    (p 8) (p 9) (p 10) (p 11) (p 12) u

theorem reflect {p : Fin 13 → K} (v : Valid p z u)
    (h : ∀ r : Fin 13 → K, Valid r u z → ∀ s, r s = 0) : ∀ s, p s = 0 := by
  have hv := h (flip z u p) (Rows.reverse v)
  have hz := left_ne_zero_of_mul_eq_one (Rows.last v)
  have hu := right_ne_zero_of_mul_eq_one (Rows.last v)
  intro s
  fin_cases s
  · exact hv 0
  · exact (mul_eq_zero.mp (hv 7)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 6)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 5)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 4)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 3)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 2)).resolve_left hu
  · exact (mul_eq_zero.mp (hv 1)).resolve_left hu
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (hv 12))).resolve_left hz
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (hv 11))).resolve_left hz
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (hv 10))).resolve_left hz
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (hv 9))).resolve_left hz
  · exact (mul_eq_zero.mp (neg_eq_zero.mp (hv 8))).resolve_left hz

end J2.EightLight
