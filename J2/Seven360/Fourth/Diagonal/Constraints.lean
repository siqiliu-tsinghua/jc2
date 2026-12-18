module

public import J2.Seven360.Fourth.Diagonal.Laws

/-! # Constraints from the low powers of the measured coordinate -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


variable {D' : Type*} [CommRing D'] {φ : K[X] → D'} {κ : K →+* D'}
    {p q r s u v : D'}

variable {a' b' c' t f g o e y z : D'}

structure Measurements (p f g o e y z : D') (φ : K[X] → D') (R L : K[X]) : Prop where
  base : p*φ 1 = 0
  lead : p*φ (X*R) = p^4*f
  next : p*φ (L*R) = p^4*g
  square : φ (X*R*(X*R)) = p^3*o
  mixed : p*φ (L*R*(X*R)) = p^4*e
  cube : φ (X*R*(X*R*(X*R))) = p^3*y
  last : φ (L*R*(X*R*(X*R))) = p^3*z

structure Constraints (p a b c s t u v f g o e y z : D') : Prop where
  n : p^4*(g-u*f) = 0
  h : p^3*(o-p*s*f) = 0
  l : p^4*(e-u*o-v*f) = 0
  k : p^3*(y-p*(s*o-t*f)) = 0
  r : p^3*(z-u*y-v*o) = 0
  left : p^4*alpha p a b s u v = 0
  right : p^4*beta p a c t u v = 0

theorem Measurements.constraints (h : Measurements p f g o e y z φ R L)
    (r : Laws p a' b' c' s t u v φ R L) (hf : IsUnit f) :
    Constraints p a' b' c' s t u v f g o e y z := by
  have h₀ := h.base
  have h₁ := h.lead
  have h₂ := h.square
  have hc := r.constrain 1
  rw [mul_one] at hc
  have ha : p^4*alpha p a' b' s u v = 0 := by
    apply hf.mul_left_cancel
    linear_combination p*hc - alpha p a' b' s u v*h₁ - beta p a' c' t u v*h₀
  refine ⟨?_,?_,?_,?_,?_,ha,?_⟩
  · have he := r.second 1
    rw [mul_one,mul_one] at he
    linear_combination p*he + u*h₁ + v*h₀ - h.next
  · have he := r.square 1
    rw [mul_one,mul_one] at he
    have hl := r.first 1
    rw [mul_one,mul_one] at hl
    linear_combination he+p*hl+s*h₁-t*h₀-h₂
  · linear_combination p*r.second (X*R)+p*u*h₂+v*h₁-h.mixed
  · linear_combination r.square (X*R)+p*r.first (X*R)+p*s*h₂-t*h₁-h.cube
  · linear_combination r.second (X*R*(X*R))+u*h.cube+v*h₂-h.last
  apply hf.mul_left_cancel
  linear_combination p*r.constrain (X*R) - beta p a' c' t u v*h₁ -
    p*alpha p a' b' s u v*h₂ - o*ha

end Diagonal

end Fourth

end J2.Seven360
