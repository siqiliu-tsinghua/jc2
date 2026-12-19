module

public import J2.ThreeEightyFour.AtlasSlide

/-! # A scalar coefficient table for the final calculation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K]

structure Grid (K : Type*) where
  q : K
  e : K
  w : K
  l : K
  a : K
  b : K
  c : K
  d : K
  f : K
  g : K
  h : K
  i : K
  j : K
  k : K
  t : K
  m : K
  n : K
  r : K
  o : K
  O : K
  v3 : K
  v2 : K
  v1 : K
  v0 : K

namespace Grid

def X (p : Grid K) := baseF K+tail7 0 p.b p.a p.c p.d p.f p.g
def Y (p : Grid K) := baseY p.w p.l+tail7 p.h p.i p.j p.k p.t p.m p.n
def V (p : Grid K) := baseV p.w p.l+tail7 p.r p.o p.O p.v3 p.v2 p.v1 p.v0
def R (p : Grid K) := quarticLine p.q p.e
def B (p : Grid K) := p.V-2*(p.R*p.Y)+p.R^2*p.X
def A (p : Grid K) := p.Y-p.R*p.X+y K*p.B
def H (p : Grid K) := p.X+2*y K*(p.Y-p.R*p.X)+y K^2*p.B
def D (p : Grid K) := p.Y^2-p.X*p.V
def residual (p : Grid K) := p.D+C (p.w^2)*(y K*x K^2*(x K+C p.q*y K)^2)
def bracket (p : Grid K) := jac p.H p.D-C (3*p.w^2)*jac p.A p.B

structure Valid (p : Grid K) : Prop where
  qn : p.q ≠ 0
  wn : p.w ≠ 0
  ln : p.l ≠ 0
  det : Bound (dir 1 1) p.residual 4
  low : Bound (dir 1 1) p.bracket 5

end Grid

variable {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

variable {q r₀ e₀ : K}

theorem Quartics.grid [CharZero K] (h : Quartics F Y V q e w b) :
    ∃ p : Grid K, p.Valid := by
  obtain ⟨s,B,a,c,d,f,g,hx⟩ := h.pin
  obtain ⟨S,I,M,D,hh,hf⟩ := (h.slide_by s).rows
  obtain ⟨r,i,j,k,t,m,n,hy⟩ := hf.free_g
  obtain ⟨u,o,O,v₃,v₂,v₁,v₀,hv⟩ := hf.free_h
  let p : Grid K := ⟨q,e+s,w,b,a,B,c,d,f,g,r,i,j,k,t,m,n,u,o,O,v₃,v₂,v₁,v₀⟩
  change slide s F = p.X at hx
  change slide s Y = p.Y at hy
  change slide s V = p.V at hv
  rw [hx,hy,hv] at hh
  have hm : M = p.B := hh.m
  have hi : I = p.A := by rw [hh.i,hm]; rfl
  have hs : S = p.H := by rw [hh.s,hm]; rfl
  have hd : D = p.D := hh.det.symm
  refine ⟨p,h.qn,h.wn,h.bn,?_,?_⟩
  · have ht := hf.det.drop
    rw [hd,sub_neg_eq_add] at ht
    exact ht
  · have ht := hh.bound
    rw [hm,hi,hs,hd] at ht
    exact ht

theorem Remaining.grid [CharZero K] [IsAlgClosed K] (h : Remaining P Q f a b J) :
    ∃ p : Grid K, p.Valid := by
  obtain ⟨F,Y,V,q,e,w,l,hg⟩ := h.quartics
  exact hg.grid

end J2.ThreeEightyFour.Atlas
