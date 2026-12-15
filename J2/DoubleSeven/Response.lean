module

public import J2.DoubleSeven.Scalar

/-! # Two scalar constraints after elimination of the angular variations -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {z ε u w a b c d r s n p q i j k t v : K}
    {F G H L M N : K[X]}
open TwoTwentyEight
variable {l o x : K}

def response₁ {K : Type*} [CommRing K] (r s x w : K) :=
  2*r*x-15*r+7*s+(35*r-15*s)*w

def response₂ {K : Type*} [CommRing K] (r s x w : K) :=
  -(3*r-5)*x^2+2*(33*r^2-113*r+8*s+70)*x*w+(-39*r^2+129*r-14*s-60)*x+
  30*(3*r-5)*(7*r-3*s)*w^2-(883*r^2-395*r*s-1493*r+669*s)*w+
  3*(91*r^2-41*r*s-149*r+67*s)

def residual {K : Type*} [CommRing K] (r s x w p a b c : K) :=
  (-3*r^2+r+2*s)*(a+3*p)+(17*r-4*s-15)*b+(3*r-5)*(c+x*p)+response₂ r s x w

/-- With x = n - p the remaining equation is affine in p and
the three quadratic coefficients. -/
structure Reduced (r s x w p q a b c : K) : Prop where
  linear : (11*r-21)*w = x+5*r-9
  slope : q = (2*r-3)*p + response₁ r s x w
  bend : residual r s x w p a b c = 0

set_option maxHeartbeats 900000 in
theorem Scalar.reduce (g : Scalar r s n p q a b c u w l o) (hx : n = x+p) :
    Reduced r s x w p q a b c := by
  subst n
  obtain ⟨h₁,h₂,h₃,g₁,g₂,g₃⟩ := g
  have hu : u = 3-(x+p)-7*w := by
    unfold f₁ at h₁
    linear_combination h₁
  subst u
  have hw : (11*r-21)*w = x+5*r-9 := by
    unfold f₂ at h₂
    linear_combination h₂
  have hq : q = (2*r-3)*p + response₁ r s x w := by
    unfold f₃ at h₃
    unfold response₁
    linear_combination h₃
  refine ⟨hw,hq,?_⟩
  subst q
  unfold j₁ f₁ at g₁
  unfold j₂ f₁ f₂ at g₂
  unfold j₃ f₂ f₃ response₁ at g₃
  unfold residual response₂
  linear_combination (3*r-5)*(g₃-4*r*g₁) - (2*s-4*r)*(2*g₂-5*g₁) -
    2*(3*r-5)*p*hw

theorem Endpoint.reduced [CharZero K] {α J κ ν : K} (h : Endpoint F G H α J ε z d κ ν r s)
    (e : EndPoint z ε) (v : Shape F G H ε z d r s n p q a b c) (hx : n = x+p) :
    ∃ w, Reduced r s x w p q a b c := by
  obtain ⟨_,_,_,_,g⟩ := h.flow
  exact ⟨_,(v.scalar e h.unit g).reduce hx⟩

end J2.DoubleSeven
