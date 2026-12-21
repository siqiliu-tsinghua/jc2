module

public import J2.TwentyFour396.Boundary

/-! # Two projective scales for the boundary equations

Use (z,u) for the shift and x for the six homogeneous coordinates
corresponding to (a,c,h,d,l,1). The cube root itself is scaled by α
in the terminal variable. Neither projective scale has to be a unit. -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K]

def line (s : Units3 K) (i y p u : K) (x : Fin 6 → K) :=
  (s.mix 1 i*(10/3-i)*u*x 0+(36/11-i)*x 1-2/11*x 2+(4-i)*x 3)*p+
    s.e3 1 i*y*u^3*x 5

def edge (s : Units3 K) (i p z u : K) (x : Fin 6 → K) :=
  s.e1 1 i*p*u*x 4+s.e2 1 i*p*z*u^2*x 5

structure Live (s : Units3 K) (y : ℕ → K) (z u : K) (x : Fin 6 → K) : Prop where
  center : (s.b-1)*x 3^2*(x 4+z*u*x 5) = x 4*(
    (s.b-1)*(2*x 3*x 2-2*u*x 3*x 4-u*x 2*x 4)+(s.b+2)*z*u^2*x 2*x 5+(2*s.b-1)*x 2^2+
    (s.e1 1 1-2)*y 1*u^3*x 2*x 5+(1-s.e1 1 2+s.e2 1 2)*y 2*u^6*x 5^2+
    4/3*x 0*y 1*u^4*x 5+2*(x 4+(s.e1 1 1-1)*z*u*x 5)*y 1*u^4*x 5+3*z^2*u^4*x 5^2)
  zero : 7/3*u*x 0+(s.b-1)*x 2+3*u*x 4+
    ((1-s.e1 1 1+s.e2 1 1)*y 1*u^3+3*s.b*z*u^2)*x 5 = 0
  one : line s 1 (y 1) 1 u x+3*((1+s.b)*u*x 4+s.b*z*u^2*x 5) = 0
  two : line s 2 (y 2) (y 1) u x+2*(edge s 1 (y 1) z u x+7/3*z*x 0)+
    3*(2*z*x 4+(1+s.b)*z^2*u*x 5) = 0
  three : line s 3 (y 3) (y 2) u x+edge s 2 (y 2) z u x+
    4/3*y 1*z*x 0+2*y 1*z*x 4+(s.e1 1 1*y 1*z^2*u+z^3)*x 5 = 0
  four : line s 4 (y 4) (y 3) u x = 0
  five : line s 5 (y 5) (y 4) u x-edge s 4 (y 4) z u x+2/3*y 3*z*x 0 = 0

def coords (α u a c h d l : K) : Fin 6 → K :=
  ![α*u^2*a,α*u^3*c,α*u^3*h,α*u^3*d,α*u^2*l,1]

set_option maxHeartbeats 1500000 in
theorem Conditions.scale [CharZero K] {a c h d l v : K} {s : Units3 K} {y : ℕ → K}
    (e : Conditions s y a c h d l v) (h₀ : y 0 = 1) (α u μ : K) :
    Live s (fun i => y i*α^i) (α*v*u) u (fun i => coords α u a c h d l i*μ) := by
  rcases e with ⟨q,e₀,e₁,e₂,e₃,e₄,e₅⟩
  norm_num [Units3.second,Units3.third,h₀] at q e₀ e₁ e₂ e₃ e₄ e₅
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [line,edge,coords]
  · linear_combination α^3*u^8*μ^3*q
  · linear_combination α*u^3*μ*e₀
  · linear_combination α*u^3*μ*e₁
  · linear_combination α^2*u^3*μ*e₂
  · linear_combination α^3*u^3*μ*e₃
  · linear_combination α^4*u^3*μ*e₄
  · linear_combination α^5*u^3*μ*e₅

end J2.TwentyFour396
