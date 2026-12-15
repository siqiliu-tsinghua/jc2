module

public import J2.LightEight.Oriented

/-! # Endpoint comparison and determination of the symmetric angular velocity -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles DoubleSeven
open Residue hiding line

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z g d₀ d₁ ε : K}
variable {M T A B : K[X]} {m : K}
open Check (value)
variable {o l h' u' v' : K}
variable {r s h j₀ j₁ : K}

section
variable {L : Type*} [CommRing L]

def divisor (x y : L) := 22*x^2-7*x-15*y
def offset (x y : L) := -(10*x^2)+3*x+7*y
def numerator (x y : L) := 10*x^2-x-9*y
def obstruction (x y : L) :=
  (11*x-21)*(-(3*x^2)+x+2*y)-divisor x y*(3-2*x)

end

structure Force (w x y r d ε a : K) : Prop where
  difference : d*((11*x-21)*a-r) = ε*(3-2*x)
  response : d*prod w*(divisor x y*a+offset x y) = ε*(prod w*(-4*x^2+x+3*y)-(x^2-y))

theorem Station.force [CharZero K] (u : Station M (C β*F) (C β^2*G) (C β^3*H) α J ε z (β*d) p ν x y)
    (s : Solution w b e g x y F G H) (he : EndPoint z ε) (hd : (mid w).eval z = d) :
    ∃ a, Force w x y (e+g-b+5*x-9) d ε a ∧
      ε*(derivative M).eval z = (13*a-7)*M.eval z := by
  obtain ⟨m,p,q,a,hr,h₁,h₂,h₃⟩ := u.rates he
  have hn := right_ne_zero_of_mul u.point.unit
  refine ⟨a,⟨?_,?_⟩,h₃⟩
  · linear_combination s.difference hr he hd hn + d*h₁
  · unfold response₁ at h₂
    unfold divisor offset
    linear_combination s.combined hr he hd hn - d*prod w*h₂ + 2*x*d*prod w*h₁

theorem Force.primitive (u : Force w x y r d ε a) (hn : prod w = -1) :
    d*((11*x-21)*offset x y+divisor x y*r) = ε*obstruction x y := by
  have he := u.response
  rw [hn] at he
  unfold obstruction
  linear_combination -(11*x-21)*he - divisor x y*u.difference

theorem symmetric (h : Force w x y r (w-1) (-1) a) (g : Force w x y r w 1 b)
    (hs : gap w = 0 ∨ prod w = -1) (hn : obstruction x y ≠ 0) : gap w = 0 := by
  rcases hs with ht|ht
  · exact ht
  apply mul_right_cancel₀ hn
  rw [zero_mul,gap]
  linear_combination w*h.primitive ht-(w-1)*g.primitive ht

theorem Force.half (u : Force w x y r d ε a) (hw : gap w = 0)
    (he : ε = 2*d) (hd : d ≠ 0) :
    divisor x y*a = numerator x y := by
  have hn : 4*prod w = -1 := by
    unfold gap at hw
    unfold prod
    linear_combination (2*w-1)*hw
  have hr := u.response
  rw [he] at hr
  apply mul_left_cancel₀ hd
  unfold numerator
  unfold offset at hr
  linear_combination -4*hr+d*(divisor x y*a+(-(10*x^2)+3*x+7*y)-2*(-4*x^2+x+3*y))*hn

end J2.LightEight
