module

public import J2.Seven360.Fourth.Diagonal.Constraints

/-! # Eliminating the recurrence coefficients -/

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

variable {a' b' c' t f g o e y z l : D'}

theorem Constraints.ratio (h : Constraints p a' b' c' s t u v f g o e y z)
    (hf : IsUnit f) (hl : g = l*f) : p^4*(l-u) = 0 := by
  have he := h.n
  rw [hl] at he
  apply hf.mul_left_cancel
  linear_combination he

theorem Constraints.first (h : Constraints p a' b' c' s t u v f g o e y z)
    (hf : IsUnit f) (hl : g = l*f) :
    p^3*((1+p*a'+p*l^2)*o+p^2*b'*f-2*p*l*e) = 0 := by
  have ha := h.left
  unfold alpha at ha
  linear_combination (1+p*a'-p*u^2)*h.h-2*u*h.l+f*ha+
    ((l+u)*o-2*e)*h.ratio hf hl

theorem Constraints.second (h : Constraints p a' b' c' s t u v f g o e y z)
    (hf : IsUnit f) (hl : g = l*f) :
    p^3*(f*z-e*o-l*(f*y-o^2)) = 0 := by
  linear_combination f*h.r-(e-u*o-v*f)*h.h-s*f*h.l-
    (l-u)*(f*h.k-o*h.h)+t*f^2*h.ratio hf hl

theorem Constraints.final (h : Constraints p a' b' c' s t u v f g o e (p*y) z)
    (hf : IsUnit f) (hg : g = 0) (ho : o = 0) :
    p^4*((1+p*a')*y*f+p^2*c'*f^2-e^2) = 0 := by
  subst o
  have hu := h.ratio hf (show g = 0*f by simp [hg])
  have hr := h.right
  unfold beta at hr
  linear_combination (1+p*a')*f*h.k + f^2*hr - (e+v*f)*h.l + p*t*f^2*u*hu

end Diagonal

end Fourth

end J2.Seven360
