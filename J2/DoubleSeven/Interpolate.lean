module

public import J2.DoubleSeven.Solve

/-! # Three samples determine the two affine variations and the quadratic response -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

/-- Residue-field values of a signed angular root, three affine solutions
of the first variation and the resulting quadratic response. -/
structure Tag where
  R : ℕ
  S : ℕ
  l : ℕ
  D : ℕ
  t₀ : ℕ
  t₁ : ℕ
  w₀ : ℕ
  w₁ : ℕ
  b₀ : ℕ
  b₁ : ℕ
  f₀ : ℕ
  f₁ : ℕ
  f₂ : ℕ

namespace Tag

variable {K L : Type*} [Field K] [Field L] {v : Tag}

def phi (v : Tag) (x : K) : K := (v.f₀:K)+x*v.f₁+x^2*v.f₂

def Fits (v : Tag) (x : K) : Prop :=
  Solved (v.R:K) v.S ((v.R:K)-v.l) (1-x) ((v.t₀:K)+x*v.t₁) ((v.w₀:K)+x*v.w₁)
    ((v.b₀:K)+x*v.b₁) (v.phi x)

instance [DecidableEq K] {x : K} : Decidable (v.Fits x) := by unfold Fits; infer_instance

theorem Fits.map {x : K} (f : K →+* L) (h : v.Fits x) : v.Fits (f x) := by
  obtain ⟨w,t,b,y⟩ := h
  have hw := congrArg f w
  have ht := congrArg f t
  have hb := congrArg f b
  have hy := congrArg f y
  simp only [phi,d₁,d₂,sourceW,sourceT,sourceB,response,rhs₀,rhs₁,rhs₂,
    g₀,g₁,g₂,h₀,h₁,h₂,map_mul,map_add,map_sub,map_neg,map_pow,map_natCast,
    map_ofNat,map_one,map_zero] at hw ht hb hy
  exact ⟨hw,ht,hb,hy⟩

set_option maxHeartbeats 2000000 in
theorem interpolate (v : Tag) (h : (2:K) ≠ 0) (a : v.Fits (0:K)) (b : v.Fits (1:K))
    (c : v.Fits (-1:K)) (x : K) : v.Fits x := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := a
  obtain ⟨b₁,b₂,b₃,b₄⟩ := b
  obtain ⟨_,_,_,c₄⟩ := c
  refine ⟨?_,?_,?_,?_⟩
  · unfold sourceW g₀ g₁ g₂ at a₁ b₁ ⊢
    linear_combination (1-x)*a₁+x*b₁
  · unfold sourceT g₀ at a₂ b₂ ⊢
    linear_combination (1-x)*a₂+x*b₂
  · unfold sourceB g₁ at a₃ b₃ ⊢
    linear_combination (1-x)*a₃+x*b₃
  apply mul_left_cancel₀ h
  simp only [phi,response,rhs₀,rhs₁,rhs₂,g₀,g₁,g₂,h₀,h₁,h₂] at a₄ b₄ c₄ ⊢
  linear_combination 2*(1-x^2)*a₄+(x^2+x)*b₄+(x^2-x)*c₄

end Tag

end J2.DoubleSeven
