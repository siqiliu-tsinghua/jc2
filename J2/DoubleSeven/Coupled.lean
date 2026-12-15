module

public import J2.DoubleSeven.Panel

/-! # Coupling the two endpoint constraints for the sixteen and twenty-four split -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H f g : K[X]}
    {d h a c r s u v m e l q t b z w x y w₀ w₁ J α π₀ π₁ ν₀ ν₁ : K}
open TwoTwentyEight

def gap₂ {K : Type*} [CommRing K] (h r u : K) := r-1-h^2*(u-1)
def gap₃ {K : Type*} [CommRing K] (h r s u v : K) := s-3*r+2-h^3*(v-3*u+2)
def start₀ (h r u x : K) := x+1-h-gap₂ h r u
def start₁ (h r u y : K) := (y+h*(h-1)+gap₂ h r u)/h^2

def tilt₀ (h r s u v x l w : K) :=
  (2*r-3)*(l+gap₂ h r u)+response₁ r s (start₀ h r u x) w-gap₃ h r s u v

def tilt₁ (h r s u v y l w : K) :=
  h*(2*u-3)*(l-gap₂ h r u)+h^3*response₁ u v (start₁ h r u y) w+gap₃ h r s u v

def bend₀ (h r s u x y l w q t : K) :=
  residual r s (start₀ h r u x) w (l+gap₂ h r u) (2*(x+l)-(y+l)/h) l (q-t)

def bend₁ (h r u v x y l w q t : K) :=
  residual u v (start₁ h r u y) w ((l-gap₂ h r u)/h^2) ((2*(y+l)/h-(x+l))/h)
    (l/h^2) ((q+2*t)/h^3)

/-- Centering x and y separately cancels the square of l from
the two remaining angular equations. -/
structure Coupled (h r s u v x y l q t w₀ w₁ : K) : Prop where
  first : (11*r-21)*w₀ = start₀ h r u x+5*r-9
  other : (11*u-21)*w₁ = start₁ h r u y+5*u-9
  left : q = tilt₀ h r s u v x l w₀
  right : q+t = tilt₁ h r s u v y l w₁
  low : bend₀ h r s u x y l w₀ q t = 0
  high : bend₁ h r u v x y l w₁ q t = 0

theorem Panels.coupled [CharZero K] (g : Panels F G H d h r s u v m e l q t)
    (h₀ : Endpoint F G H α J (-1) 0 d π₀ ν₀ r s)
    (h₁ : Endpoint F G H α J 1 1 (d*h) π₁ ν₁ u v) (hn : h ≠ 0)
    (hx : x = m-l) (hy : y = h*(m+e)-l) : ∃ w₀ w₁, Coupled h r s u v x y l q t w₀ w₁ := by
  obtain ⟨w₀,f⟩ := h₀.reduced (.inl ⟨rfl,rfl⟩) g.left (x := start₀ h r u x)
    (by rw [hx]; unfold start₀ gap₂; ring)
  obtain ⟨w₁,k⟩ := h₁.reduced (.inr ⟨rfl,rfl⟩) (g.right hn) (x := start₁ h r u y)
    (by rw [hy]; unfold start₁ gap₂; field_simp; ring)
  refine ⟨w₀,w₁,f.linear,k.linear,?_,?_,?_,?_⟩
  · unfold tilt₀ gap₂ gap₃
    linear_combination f.slope
  · have hh := k.slope
    field_simp at hh
    unfold tilt₁ gap₂ gap₃
    linear_combination hh
  · unfold bend₀ gap₂
    rw [show l+(r-1-h^2*(u-1)) = r-1-h^2*(u-1)+l by ring,
      show 2*(x+l)-(y+l)/h = m-e by rw [hx,hy]; field_simp; ring]
    exact f.bend
  · unfold bend₁ gap₂
    rw [show l-(r-1-h^2*(u-1)) = h^2*(u-1)-(r-1)+l by ring,
      show 2*(y+l)/h-(x+l) = m+2*e by rw [hx,hy]; field_simp; ring]
    exact k.bend

end J2.DoubleSeven
