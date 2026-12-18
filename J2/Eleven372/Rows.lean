module

public import J2.Good.Polynomial

/-! # Seven homogeneous conditions from the short clock -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial
open scoped Classical

namespace Mother

/-- The five scalar coordinates are the lower coefficients of a monic quintic.
Their respective weights are 5, 4, 3, 2, 1. -/
structure Rows {S : Type*} [CommRing S] (d a t u v w y z : S) : Prop where
  r7 : 24*z+22*a-24*d = 21*(8*t)
  r6 : 27*y+(25*a-30*d)*z+23*a*t-3*d*(a-d) = 21*(27*t^2-d*t)
  r5 : 30*w+(28*a-36*d)*y+(26*a*t-6*d*(a-d))*z-4*a*t*d = 21*(50*t^3-6*d*t^2)
  r4 : 33*v+(31*a-42*d)*w+(29*a*t-9*d*(a-d))*y-7*a*t*d*z = 21*(55*t^4-15*d*t^3)
  r3 : 36*u+(34*a-48*d)*v+(32*a*t-12*d*(a-d))*w-10*a*t*d*y = 21*(36*t^5-20*d*t^4)
  r2 : (37*a-54*d)*u+(35*a*t-15*d*(a-d))*v-13*a*t*d*w = 21*(13*t^6-15*d*t^5)
  ends : 19*a*((t+d)*(d^5+z*d^4+y*d^3+w*d^2+v*d+u)+t*u) = 21*((t+d)^7+t^7)

section
variable {S T : Type*} [CommRing S] [CommRing T] {q r s x u v w y z : S}

theorem Rows.map (h : Rows q r s u v w y z) (φ : S →+* T) :
    Rows (φ q) (φ r) (φ s) (φ u) (φ v) (φ w) (φ y) (φ z) := by
  constructor
  · simpa only [map_add,map_mul,map_sub,map_ofNat] using congrArg φ h.r7
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.r6
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.r5
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.r4
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.r3
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.r2
  · simpa only [map_add,map_mul,map_sub,map_ofNat,map_pow] using congrArg φ h.ends

theorem Rows.of_map (φ : S →+* T) (hi : Function.Injective φ)
    (h : Rows (φ q) (φ r) (φ s) (φ u) (φ v) (φ w) (φ y) (φ z)) :
    Rows q r s u v w y z := by
  constructor <;> apply hi <;> simp only [map_add,map_mul,map_sub,map_ofNat,map_pow]
  · exact h.r7
  · exact h.r6
  · exact h.r5
  · exact h.r4
  · exact h.r3
  · exact h.r2
  · exact h.ends

theorem Rows.scale (h : Rows 1 r s u v w y z) (x : S) :
    Rows x (r*x) (s*x) (u*x^5) (v*x^4) (w*x^3) (y*x^2) (z*x) := by
  constructor
  · linear_combination x*h.r7
  · linear_combination x^2*h.r6
  · linear_combination x^3*h.r5
  · linear_combination x^4*h.r4
  · linear_combination x^5*h.r3
  · linear_combination x^6*h.r2
  · linear_combination x^7*h.ends

end

end Mother
end J2.Eleven372
