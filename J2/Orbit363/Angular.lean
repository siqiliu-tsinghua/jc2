module

public import J2.Orbit363.Bottom
public import J2.Orbit363.Normalize

/-! # The terminal moment obstruction and the two possible residue ratios -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


def Ratio (x y : K) : Prop :=
  15*x+y = 0 ∨ 468*x^2+30*x*y+y^2 = 0

namespace Polar

variable [CharZero K] (p : Polar Z Y θ J u)
include p

theorem impossible (h₂ : Amplitude Z ((X+C θ)^2*Y) 0)
    (h₃ : Amplitude Z Y 0 ∨ Amplitude Z ((X+C θ)^3*Y) 0) : False := by
  obtain ⟨A,B,f,hm⟩ := p.normalize
  obtain ⟨S,T,U,V,W,r⟩ := rows f (div_ne_zero p.nonzero (pow_ne_zero _ p.unit))
  have h₁ : Amplitude A (X*B) 0 := by
    simpa using hm (i := 1) (v := 0) (by simpa using p.first)
  rcases h₃ with h₀|h₃
  · exact r.full h₁ (r.zero (by simpa using hm (i := 0) (v := 0) (by simpa using h₀)))
  obtain ⟨F,G,H,D,q,h,k,s,he,hk⟩ := r.bands h₁ (v := 0) (by simpa using hm h₂)
  exact s.obstruction ((mul_eq_zero.mp he.symm).resolve_left s.rn)
    (hk rfl (by simpa using hm h₃))

theorem law (h₂ : Amplitude Z ((X+C θ)^2*Y) ν) (hn : ν ≠ 0) : Ratio (ν^3*u^2) J := by
  obtain ⟨A,B,f,hm⟩ := p.normalize
  obtain ⟨S,T,U,V,W,r⟩ := rows f (div_ne_zero p.nonzero (pow_ne_zero _ p.unit))
  have h₁ : Amplitude A (X*B) 0 := by
    simpa using hm (i := 1) (v := 0) (by simpa using p.first)
  obtain ⟨F,G,H,D,q,h,k,s,he,_⟩ := r.bands h₁ (hm h₂)
  have hu := p.unit
  have hw := s.law (right_ne_zero_of_mul (he.symm.trans_ne (div_ne_zero hn hu)))
  rw [← he] at hw
  rcases hw with hl|hl
  · left
    field_simp at hl
    linear_combination hl
  right
  field_simp at hl
  linear_combination hl

end Polar

end J2.Orbit363
