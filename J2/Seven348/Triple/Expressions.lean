module

public import J2.Seven348.Triple.Laws

/-! # Removing the logarithmic derivatives using the reduced clock -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}
    {e m ρ τ l n p q H : K}

def firstExpr {F : Type*} [CommRing F] (y e m c b H p : F) :=
  2*e*p+(16*b+10*c)*e*m^4-10*c*y*m^4+5*c*H

def secondExpr {F : Type*} [CommRing F] (y e m g c b H q : F) :=
  2*e^2*q-32*b*g*e*m^4+c*(g*H-30*g*y*m^4+2*g*(e+2*y)*m^4+
    16*m^5-6*e*(e+2*y)^2*m^3+6*(g+1)*e*m^4+10*e*m^4+80*e*y^2*m^3)

theorem simplify_poles (he : e*m^5 = 1) (hg : g = i*e) (hh : h*e = 1)
    (hρ : e+2*y = m*ρ) (hτ : g+1 = m*τ) (hk : b*e = m*k)
    (hH : 2*g*m^5+10*e*y*m^4 = e*H)
    (hf : e*(10*c*y*m^4+e*p) = -8*k-5*c*i-5*c*ρ)
    (hl : e*((5*m^4+40*y^2*m^3)*c+g*p+e*q) =
      8*k*i-6*c*i^2-6*c*i*ρ-8*c*h+3*c*ρ^2-3*c*τ) :
    firstExpr y e m c b H p = 0 ∧ secondExpr y e m g c b H q = 0 := by
  have hr : ρ = e*(e+2*y)*m^4 := by linear_combination -e*m^4*hρ-ρ*he
  have hs : τ = e*(g+1)*m^4 := by linear_combination -e*m^4*hτ-τ*he
  have ht : k = b*e^2*m^4 := by linear_combination -e*m^4*hk-k*he
  have hi : i = g*m^5 := by linear_combination -m^5*hg-i*he
  have hu : h = m^5 := by linear_combination m^5*hh-h*he
  have h₀ : H = 2*g*m^10+10*y*m^4 := by
    linear_combination -m^5*hH+(10*y*m^4-H)*he
  rw [hr,hs,ht,hi,hu] at hl
  rw [hr,ht,hi] at hf
  rw [h₀,firstExpr,secondExpr]
  constructor
  · apply mul_left_cancel₀ (left_ne_zero_of_mul (he.symm ▸ one_ne_zero : e*m^5 ≠ 0))
    linear_combination 2*hf+10*c*g*m^5*he
  linear_combination 2*hl-2*g*m^5*hf+
    2*(p*e*g+16*b*e*g*m^4+3*c*e^3*m^3+12*c*e^2*m^3*y-c*e*g*m^4+
      12*c*e*m^3*y^2+8*c*g*m^4*y)*he

end J2.Seven348.Triple
