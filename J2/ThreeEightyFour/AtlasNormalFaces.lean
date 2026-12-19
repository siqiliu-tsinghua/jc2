module

public import J2.ThreeEightyFour.AtlasShear

/-! # Normalize the seven top forms -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

structure NormalFaces (F Y V D : Plane K) (q w b : K) : Prop where
  f : Cap (dir 1 1) F 4 (-(x K^2*y K^2))
  g : Cap (dir 1 1) Y 4 (C b*(x K*y K^3))
  h : Cap (dir 1 1) V 4 (-(C (b^2)*y K^4))
  det : Cap (dir 1 1) D 5 (-(C (w^2)*(y K*x K^2*(x K+C q*y K)^2)))
  f₂ : Cap (axis 0) F 2 (x K^2*(y K*(1-y K)))
  g₂ : Cap (axis 0) Y 2 (C w*(x K^2*(y K-1)))
  h₂ : Cap (axis 0) V 2 (-(C (w^2)*x K^2))

theorem Scale.f₂ (p : Scale z v d e κ l t a c q w b) : c*(κ^2*z^2)*a^2*d^2 = -1 := by linear_combination p.f

theorem Faces.normalize (h : Faces F Y V D z v d e κ l t) (p : Scale z v d e κ l t a c q w b) :
    NormalFaces (C c*push a d z F) (C (d*c)*push a d z Y)
      (C (d^2*c)*push a d z V) (C (d^2*c^2)*push a d z D) q w b := by
  constructor
  · apply (h.f.push_total a d z c).replace
    simp only [map_mul,map_pow,push_C,push_y,p.first]
    have hh := congrArg (C : K →+* Plane K) p.f
    simp only [map_mul,map_pow,map_neg,map_one] at hh ⊢
    linear_combination x K^2*y K^2*hh
  · apply (h.g.push_total a d z (d*c)).replace
    simp only [map_mul,map_pow,push_C,push_y,p.first,← p.g]
    ring
  · apply (h.h.push_total a d z (d^2*c)).replace
    simp only [map_mul,map_pow,push_C,push_y]
    have hh := congrArg (C : K →+* Plane K) p.h
    simp only [map_mul,map_pow,map_neg] at hh
    linear_combination y K^4*hh
  · apply (h.det.push_total a d z (d^2*c^2)).replace
    simp only [map_mul,map_pow,push_C,push_y,p.first,p.second]
    have hh := congrArg (C : K →+* Plane K) p.det
    simp only [map_mul,map_pow,map_neg] at hh
    linear_combination y K*x K^2*(x K+C q*y K)^2*hh
  · apply (h.f₂.push_axis a d z c).replace
    simp only [map_mul,map_pow,map_sub,subst_C,subst_x,subst_y]
    have hh := congrArg (C : K →+* Plane K) p.f₂
    simp only [map_mul,map_pow,map_neg,map_one] at hh
    linear_combination x K^2*y K*(y K-1)*hh
  · apply (h.g₂.push_axis a d z (d*c)).replace
    simp only [map_mul,map_pow,map_sub,subst_C,subst_x,subst_y,← p.g₂]
    ring
  · apply (h.h₂.push_axis a d z (d^2*c)).replace
    simp only [map_mul,map_pow,subst_C,subst_x]
    have hh := congrArg (C : K →+* Plane K) p.h₂
    simp only [map_mul,map_pow,map_neg] at hh
    linear_combination x K^2*hh

end J2.ThreeEightyFour.Atlas
