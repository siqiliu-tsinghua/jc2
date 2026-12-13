module

public import J2.Poles.EndForm

/-! # Two nonzero coefficients of the fourfold (3,4) terminal form

Use a = 3p, b = 3p²+e, c = p³+pe+f. The first missing coefficient
of the cube root detects e, and the residue of the square detects f. -/

@[expose] public section
namespace J2.TwoHundred

variable {K : Type*} [Field K] {a b c d u v w z t : K}

structure Scalars (a b c d u v w z t : K) : Prop where
  first : -3*u+4*a = 0
  second : -6*v+a*u+8*b = 0
  third : -9*w-2*a*v+5*b*u+12*c = 0
  fourth : -12*z-5*a*w+2*b*v+9*c*u+16*d = 0
  fifth : -15*t-8*a*z-b*w+6*c*v+13*d*u = 0
  sixth : -11*a*t-4*b*z+3*c*w+10*d*v = 0
  seventh : -b*t+d*w = 0
  eighth : -3*c*t+4*d*z = 0
  last : d*t ≠ 0

variable [CharZero K]

theorem Scalars.read (h : Scalars a b c d u v w z t) :
    ∃ p e f : K, e ≠ 0 ∧ f ≠ 0 ∧ a = 3*p ∧ b = 3*p^2+e ∧ c = p^3+p*e+f ∧
      u = 4*p ∧ v = 4*e/3+6*p^2 ∧ w = 8*e*p/3+4*f/3+4*p^3 := by
  obtain ⟨p,rfl⟩ : ∃ p : K, a = 3*p := ⟨a/3,by ring⟩
  obtain ⟨e,rfl⟩ : ∃ e : K, b = 3*p^2+e := ⟨b-3*p^2,by ring⟩
  obtain ⟨f,rfl⟩ : ∃ f : K, c = p^3+p*e+f := ⟨c-(p^3+p*e),by ring⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  have hu : u = 4*p := by linear_combination -h₁/3
  subst u
  have hv : v = 4*e/3+6*p^2 := by linear_combination -h₂/6
  subst v
  have hw : w = 8*e*p/3+4*f/3+4*p^3 := by linear_combination -h₃/9
  subst w
  have hz : z = 4*d/3+2*e^2/9+4*e*p^2/3+4*f*p/3+p^4 := by linear_combination -h₄/12
  subst z
  have ht : t = 4*d*p/3+4*e*f/9 := by linear_combination -h₅/15
  subst t
  have hd := left_ne_zero_of_mul h₉
  have hf : f ≠ 0 := by
    rintro rfl
    have hp : p ≠ 0 := fun he => h₉ (by rw [he]; ring)
    have he : e = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero hd hp)
      linear_combination 3/4*h₇
    subst e
    exact pow_ne_zero 2 hd (by linear_combination 3/16*h₈)
  have he : e ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hf (by linear_combination h₆/4)
  exact ⟨p,e,f,he,hf,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Scalars.cube (h : Scalars a b c d u v w z t) : 3*b ≠ a^2 := by
  obtain ⟨p,e,_,he,_,rfl,rfl,_⟩ := h.read
  intro hh
  exact he (by linear_combination hh/3)

theorem Scalars.residue (h : Scalars a b c d u v w z t) :
    2*c+2*a*b ≠ w+v*(2*a-u)+u*(a^2+2*b-v-u*(2*a-u)) := by
  obtain ⟨p,e,f,_,hf,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h.read
  intro hh
  exact hf (by linear_combination 3/2*hh)

end J2.TwoHundred
