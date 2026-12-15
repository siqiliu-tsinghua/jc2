module

public import J2.DoubleSeven.Observe
public import J2.Good.Polynomial

/-! # Eliminating the free variations in the two linear systems -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] {N A F G H : K[X]} {ε z d b a u w m J : K}
    {n R S α β γ t v l r : K} {P Q Z : Plane K}

open TwoTwentyEight

def d₁ (R S : K) := 7*R+15*S-22*R^2
def d₂ (R S : K) := 24*S-36*R^2+12*R

def sourceW (R S α n : K) :=
  -(g₂ R S n α 0-2*R*g₁ R n α 0+R*g₀ n)
def sourceT (n w : K) := -g₀ n-7*w
def sourceB (R n α t w : K) := -g₁ R n α 0-6*t-11*w*R

def rhs₀ (n w : K) := 6*h₀ n+12*w*g₀ n
def rhs₁ (R n α t w β : K) :=
  6*h₁ R n α β 0+12*t*g₀ n+24*w*g₁ R n α β
def rhs₂ (R S n α t w β : K) :=
  6*h₂ R S n α β 0+24*t*g₁ R n α β+36*w*g₂ R S n α β

def response (R S n α t w β : K) :=
  let U := rhs₀ n w
  let V := rhs₁ R n α t w β
  let W := rhs₂ R S n α t w β
  d₂ R S*(5*U-2*V)+(36*R-60)*(W-2*R*V+R*U)+24*d₂ R S*(12*α-6*β)

def Solved (R S α n t w β y : K) : Prop :=
  d₁ R S*w = sourceW R S α n ∧ 2*t = sourceT n w ∧ 2*β = sourceB R n α t w ∧
    24*d₂ R S*(R-α)*y = response R S n α t w β

instance [DecidableEq K] {y : K} : Decidable (Solved R S α n t w β y) := by
  unfold Solved
  infer_instance

theorem System.last (s : System R S n α β γ t w a b) :
    24*d₂ R S*(γ-6*β+12*α) = response R S n α t w β := by
  have e₀ : rhs₀ n w+4*a+12*b = 0 := s.v₀
  have e₁ : rhs₁ R n α t w β+12*γ+10*a+18*b*R = 0 := by
    have h := s.v₁
    unfold rhs₁; unfold h₁ at h ⊢
    linear_combination h
  have e₂ : rhs₂ R S n α t w β+24*R*γ+16*a*R+24*b*S = 0 := by
    have h := s.v₂
    unfold rhs₂; unfold h₂ at h ⊢
    linear_combination h
  unfold response d₂
  dsimp only
  linear_combination (24*S-36*R^2+12*R)*(2*e₁-5*e₀)+(60-36*R)*(e₂-2*R*e₁+R*e₀)

theorem System.solve (s : System R S n α β γ t w a b) (hl : R-α ≠ 0) :
    Solved R S α n t w β ((γ-6*β+12*α)/(R-α)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have h := s.u₂
    have h' := s.u₁
    unfold sourceW d₁
    unfold g₂ at h ⊢
    unfold g₁ at h' ⊢
    linear_combination h-2*R*h'+R*s.u₀
  · unfold sourceT; linear_combination s.u₀
  · have h := s.u₁
    unfold sourceB; unfold g₁ at h ⊢
    linear_combination h
  rw [mul_assoc (24*d₂ R S),mul_div_cancel₀ _ hl,s.last]

end J2.DoubleSeven
