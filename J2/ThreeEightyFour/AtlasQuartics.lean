module

public import J2.ThreeEightyFour.AtlasBrackets

/-! # A common system of quartics for the last three diagrams -/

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

def quarticLine (q e : K) := x K+C q*y K+C e

structure Quartics (F Y V : Plane K) (q e w b : K) : Prop where
  qn : q ≠ 0
  wn : w ≠ 0
  bn : b ≠ 0
  rows : ∃ S I M D, Brackets S I M D F Y V (quarticLine q e) (3*w^2) ∧ NormalFaces F Y V D q w b

variable [CharZero K] [IsAlgClosed K]

theorem Reduced.quartics (h : Reduced P Q S I M D N F z v d e) (hr : Bound (dir 1 1) R 5)
    (hj : localJac 16 24 P Q = C J*x K^33*R) :
    ∃ F Y V q e w b, Quartics (K := K) F Y V q e w b := by
  obtain ⟨κ,hk,hf,hn⟩ := h.heads
  obtain ⟨ρ,Y,V,u,ht⟩ := h.trim (κ := κ) ⟨hk,hf,hn⟩
  obtain ⟨l,t,hl,ht',he,hg⟩ := u.faces h ht
  obtain ⟨a,c,q,w,b,p⟩ := scale_exists h.data.raw.zn h.data.raw.vn h.data.raw.diff
    h.data.raw.dn hk hl ht' he
  have hh := (u.brackets h hr hj).rescale p.weight a z
  rw [p.line_at] at hh
  exact ⟨_,_,_,q,d*ρ,w,b,p.qn,p.wn,p.bn,_,_,_,_,hh,hg.normalize p⟩

theorem Remaining.quartics (h : Remaining P Q f a b J) :
    ∃ F Y V q e w b, Quartics (K := K) F Y V q e w b := by
  obtain ⟨R,G,S,c,z,v,w,d,J',p⟩ := h.frame
  obtain ⟨U,V,u,hn⟩ := p.normal
  obtain ⟨I,M,D,N,F,e,hg⟩ := u.reduced hn
  exact hg.quartics (quint_top u.an b c z w).bound u.folded_jac

end J2.ThreeEightyFour.Atlas
