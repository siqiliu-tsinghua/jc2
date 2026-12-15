module

public import J2.DoubleSeven.Normalize
public import J2.Check.Eliminate3

/-! # A division-free test for simultaneous angular and cubic rows -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check.Bezout3

variable {K L : Type*} [CommRing K] [CommRing L]

/-- The angular values, slope ratio and inverses used to solve the
two linear angular equations. All subsequent operations are polynomial. -/
structure Frame (K : Type*) where
  r : K
  s : K
  u : K
  v : K
  h : K
  k : K
  j : K
  i₀ : K
  i₁ : K

namespace Frame

variable (p : Frame K) (A l : K)

def gap := gap₂ p.h p.r p.u
def delta := gap₃ p.h p.r p.s p.u p.v
def D := (1-p.h)*p.gap
def x := p.j*(A-p.D)
def y := p.k*A-p.D
def z₀ := p.x A+1-p.h-p.gap
def z₁ := p.j^2*(p.y A+p.h*(p.h-1)+p.gap)
def w₀ := p.i₀*(p.z₀ A+5*p.r-9)
def w₁ := p.i₁*(p.z₁ A+5*p.u-9)

def q₀ := (2*p.r-3)*(l+p.gap)+response₁ p.r p.s (p.z₀ A) (p.w₀ A)-p.delta
def q₁ := p.h*(2*p.u-3)*(l-p.gap)+p.h^3*response₁ p.u p.v (p.z₁ A) (p.w₁ A)+p.delta
def t := p.q₁ A l-p.q₀ A l

def low := residual p.r p.s (p.z₀ A) (p.w₀ A) (l+p.gap)
    (2*(p.x A+l)-p.j*(p.y A+l)) l (p.q₀ A l-p.t A l)
def high := residual p.u p.v (p.z₁ A) (p.w₁ A) (p.j^2*(l-p.gap))
    (p.j*(2*p.j*(p.y A+l)-(p.x A+l))) (p.j^2*l) (p.j^3*(p.q₀ A l+2*p.t A l))
def skew := slopeSkew p.h p.r p.u p.k A l (p.t A l)

def test := triple p.low p.high p.skew

def map (φ : K →+* L) : Frame L :=
  ⟨φ p.r,φ p.s,φ p.u,φ p.v,φ p.h,φ p.k,φ p.j,φ p.i₀,φ p.i₁⟩

theorem test_map (φ : K →+* L) : φ p.test = (p.map φ).test := by
  apply triple_map <;> intro a b <;>
    simp only [low,high,skew,Frame.map,slopeSkew,t,q₀,q₁,residual,response₁,response₂,
      w₀,w₁,z₀,z₁,x,y,gap,D,delta,gap₂,gap₃,map_mul,map_pow,map_add,map_sub,map_neg,
      map_one,map_ofNat]

end Frame

end Extra

end J2.DoubleSeven
