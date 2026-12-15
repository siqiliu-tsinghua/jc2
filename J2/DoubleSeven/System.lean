module

public import J2.DoubleSeven.AtPoint

/-! # Normalizing the six equations at one endpoint -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

/-- Endpoint equations are written with the sign absorbed into the
first derivatives. This gives the same system at zero and one. -/
def g₀ (n : K) := 2*(n-3)
def g₁ (R n α β : K) := 2*(n*α+β-5*R)
def g₂ (R S n α β : K) := 2*(n*α^2+2*R*β-7*S)
def h₀ (n : K) := -12*n+24
def h₁ (R n α β γ : K) := 4*n*β+2*γ-20*(n*α+β)+60*R
def h₂ (R S n α β γ : K) := 8*n*α*β+4*β^2+4*R*γ-28*(n*α^2+2*R*β)+112*S

structure System (R S n α β γ t w a b : K) : Prop where
  u₀ : g₀ n+2*t+7*w = 0
  u₁ : g₁ R n α β+6*t+11*w*R = 0
  u₂ : g₂ R S n α β+10*t*R+15*w*S = 0
  v₀ : 6*h₀ n+12*w*g₀ n+4*a+12*b = 0
  v₁ : 6*h₁ R n α β γ+12*t*g₀ n+24*w*g₁ R n α β+10*a+18*b*R = 0
  v₂ : 6*h₂ R S n α β γ+24*t*g₁ R n α β+36*w*g₂ R S n α β+16*a*R+24*b*S = 0

structure Reading (F G H : K[X]) (ε m d R S n α β γ : K) : Prop where
  f₆ : d*F.coeff 6 = ε*m
  f₄ : F.coeff 4 = ε*m
  f₂ : F.coeff 2 = ε*m*d*R
  f₀ : F.coeff 0 = ε*m*d^2*S
  g₅ : G.coeff 5 = m*g₀ n
  g₃ : G.coeff 3 = m*d*g₁ R n α β
  g₁' : G.coeff 1 = m*d^2*g₂ R S n α β
  h₆ : H.coeff 6 = ε*m*h₀ n
  h₄ : H.coeff 4 = ε*m*d*h₁ R n α β γ
  h₂' : H.coeff 2 = ε*m*d^2*h₂ R S n α β γ

theorem Reading.system (r : Reading F G H ε m d R S n α β γ) (j : Raw F G H u w a b)
    (he : ε*ε = 1) (hm : m ≠ 0) (hd : d ≠ 0) :
    System R S n α β γ (u*ε/d) (w*ε) (a/d) b := by
  have hn : ε ≠ 0 := by intro hh; simp [hh] at he
  obtain ⟨e₀,e₁,e₂,f₀,f₁,f₂⟩ := j
  rw [r.g₅,r.f₄] at e₀
  rw [r.g₃,r.f₄,r.f₂] at e₁
  rw [r.g₁',r.f₂,r.f₀] at e₂
  rw [r.h₆,r.g₅,r.f₄] at f₀
  rw [r.h₄,r.g₅,r.g₃,r.f₄,r.f₂] at f₁
  rw [r.h₂',r.g₃,r.g₁',r.f₂,r.f₀] at f₂
  constructor
  · field_simp
    apply mul_left_cancel₀ hm
    linear_combination d*e₀-2*u*r.f₆
  · field_simp
    apply mul_left_cancel₀ hm
    linear_combination e₁
  · field_simp
    apply mul_left_cancel₀ (mul_ne_zero hm hd)
    linear_combination e₂
  · field_simp
    apply mul_left_cancel₀ (mul_ne_zero hn hm)
    linear_combination d*f₀ - 4*a*r.f₆ + 12*d*w*m*g₀ n*he
  · field_simp
    apply mul_left_cancel₀ (mul_ne_zero hn hm)
    linear_combination f₁ + (12*u*m*g₀ n+24*d*w*m*g₁ R n α β)*he
  · field_simp
    apply mul_left_cancel₀ (mul_ne_zero hn (mul_ne_zero hm hd))
    linear_combination f₂ + (24*u*d*m*g₁ R n α β+36*d^2*w*m*g₂ R S n α β)*he

end J2.DoubleSeven
