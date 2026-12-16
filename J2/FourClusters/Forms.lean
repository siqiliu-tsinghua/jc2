module

public import J2.FourClusters.Frame

/-! # Explicit quartic and cubic forms in the two coordinate systems -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

structure Quart (K : Type*) where
  g₃ : K
  g₂ : K
  g₁ : K
  g₀ : K

structure Cubic (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  t : K

def term (a : K) (i j : ℕ) : Plane K := MvPolynomial.C a*(x K^i*y K^j)

namespace Quart

variable (G : Quart K)

def raw (l : K) := term (1:K) 0 4 + term G.g₃ 1 3 + term G.g₂ 2 2 +
  term G.g₁ 3 1 + term G.g₀ 4 0 + term l 0 1

def poly := X^4+C G.g₃*X^3+C G.g₂*X^2+C G.g₁*X+C G.g₀

def plane (l : K) := vertical G.poly+MvPolynomial.C l*x K*y K

theorem physical (l : K) : phys 4 (G.raw l) = G.plane l := by
  simp only [raw,term,phys_add,phys_term]
  norm_num [plane,poly]
  ring

theorem read (f : K[X]) (l : K) :
    atCurve f (G.raw l) = f^4+C G.g₃*X*f^3+C G.g₂*X^2*f^2+
      C G.g₁*X^3*f+C G.g₀*X^4+C l*f := by
  simp [raw,term]
  ring

end Quart

namespace Cubic

variable (A : Cubic K)

def raw := term A.a 0 3+term A.b 1 2+term A.c 2 1+term A.d 3 0+term A.t 0 0

def poly := C A.a*X^3+C A.b*X^2+C A.c*X+C A.d

def plane := vertical A.poly+MvPolynomial.C A.t*x K

def outer (l : K) := A.t-l*A.a

theorem physical : phys 3 A.raw = A.plane := by
  simp only [raw,term,phys_add,phys_term]
  norm_num [plane,poly]

theorem read (f : K[X]) : atCurve f A.raw =
    C A.a*f^3+C A.b*X*f^2+C A.c*X^2*f+C A.d*X^3+C A.t := by
  simp [raw,term]
  ring

theorem inside : (border A.raw).eval 0 = A.t := by simp [raw,term]

theorem outside (h : z^3 = -l) : (border A.raw).eval z = A.outer l := by
  simp [raw,term,h,outer]; ring

end Cubic

theorem cubic_form (h : Band V 3) : ∃ A : Cubic K, V = A.raw := by
  refine ⟨⟨entry V 0 3,entry V 1 2,entry V 2 1,entry V 3 0,entry V 0 0⟩,?_⟩
  apply slice_ext
  intro j
  ext i
  simp only [slice_coeff,Cubic.raw,term,entry_add,entry_monomial]
  split_ifs with h₀ h₁ h₂ h₃ h₄
  all_goals try omega
  all_goals first
    | (rcases ‹_ ∧ _› with ⟨rfl,rfl⟩; simp)
    | (simp; by_contra he; have := h.bound_grid he; omega)

theorem quart_form (h : Frame U V W f l J) : ∃ G : Quart K, U = G.raw l := by
  have h₄ : entry U 0 4 = 1 := by
    rw [entry,← border_coeff,h.rim]
    norm_num [coeff_X_pow,coeff_C_mul,coeff_X]
  have h₁ : entry U 0 1 = l := by
    rw [entry,← border_coeff,h.rim]
    norm_num [coeff_X_pow,coeff_C_mul,coeff_X]
  refine ⟨⟨entry U 1 3,entry U 2 2,entry U 3 1,entry U 4 0⟩,?_⟩
  apply slice_ext
  intro j
  ext i
  simp only [slice_coeff,Quart.raw,term,entry_add,entry_monomial]
  split_ifs
  all_goals try omega
  all_goals first
    | (rcases ‹_ ∧ _› with ⟨rfl,rfl⟩; simp [h₄,h₁])
    | (simp; by_contra he; have := h.first.bound_grid he
       obtain ⟨rfl,rfl⟩ : i = 1 ∧ j = 0 := by omega
       exact he h.flat)

end J2.FourClusters
