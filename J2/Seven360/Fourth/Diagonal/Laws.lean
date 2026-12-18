module

public import J2.Seven360.Fourth.Diagonal.Basis

/-! # The quadratic relation between the two diagonal operators -/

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

theorem Rule.quadratic (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) {c : K}
    (ht : L^2 = A+C a*X^2+C b*X^3+C c*X^4) (H : K[X]) :
    φ (L*R*(L*R*H)) = (1+p*κ a)*φ (R*H)+p*κ b*φ (X*R*H)+p^2*κ c*φ H := by
  have he : L*R*(L*R*H) = A*(R*(R*H))+C a*(X*R*(X*R*H))+
      C b*(X*(X*R*(X*R*H)))+C c*(X*(X*R*(X*(X*R*H)))) := by
    linear_combination R^2*H*ht
  rw [he,h.sum,h.sum,h.sum,h.inverse hn ha,h.scalar,h.scalar,h.scalar,
    h.square hn ha,h.stride hn ha,h.stride hn ha,h.stride hn ha]
  ring

structure Laws (p a b c s t u v : D') (φ : K[X] → D') (R L : K[X]) : Prop where
  first : ∀ H, φ (R*H) = s*φ (X*R*H)-t*φ H
  second : ∀ H, φ (L*R*H) = u*φ (X*R*H)+v*φ H
  square : ∀ H, φ (X*R*(X*R*H)) = p*φ (R*H)
  quad : ∀ H, φ (L*R*(L*R*H)) = (1+p*a)*φ (R*H)+p*b*φ (X*R*H)+p^2*c*φ H

theorem Rule.laws (h : Rule φ κ A 2 p) (hn : p^n = 0)
    (ha : X^(2*n) ∣ A*R-1) {c : K} (ht : L^2 = A+C a*X^2+C b*X^3+C c*X^4) :
    ∃ s t u v, Laws p (κ a) (κ b) (κ c) s t u v φ R L := by
  obtain ⟨s,t,h₁⟩ := h.basis hn ha R
  obtain ⟨u,v,h₂⟩ := h.basis hn ha (L*R)
  exact ⟨s,-t,u,v,fun H => by rw [h₁,neg_mul,sub_neg_eq_add],h₂,h.square hn ha,h.quadratic hn ha ht⟩

variable {a' b' c' t : D'}

def alpha (p a b s u v : D') := (1+p*a-p*u^2)*s+p*b-2*u*v

def beta (p a c t u v : D') := -(1+p*a-p*u^2)*t+p^2*c-v^2

theorem Laws.constrain (h : Laws p a' b' c' s t u v φ R L) (H : K[X]) :
    alpha p a' b' s u v*φ (X*R*H)+beta p a' c' t u v*φ H = 0 := by
  have hh := h.quad H
  rw [h.second,mul_left_comm (X*R) (L*R),h.second,h.second,h.square,h.first] at hh
  unfold alpha beta
  linear_combination -hh

end Diagonal

end Fourth

end J2.Seven360
