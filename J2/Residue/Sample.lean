module

public import J2.Residue.DeepSharp
public import J2.Residue.Linear
public import J2.Residue.LinearWeight

/-! # A single coefficient of the residue with full special fibre -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q R G T : Plane K}
    {v w : K} {i j k m N : ℕ}

/-- Record the residue with the full monic factor on the special fibre.
The prepared factor may differ from the original denominator. -/
def Sample (P Q : Plane K) (m N i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P Q B R m N ∧ border B = border P ∧ entry R i (m-1) = v

theorem Sample.add (h : Sample P Q m N i v) (g : Sample P T m N i w) :
    Sample P (Q+T) m N i (v+w) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨D,S,g,hd,rfl⟩ := g
  exact ⟨B,_,h.plus g (hb.trans hd.symm),hb,entry_add ..⟩

theorem Sample.pad (h : Sample P Q m N i v) (a : K) (j : ℕ) :
    Sample P (MvPolynomial.C a*(x K^j*Q)) m N (i+j) (a*v) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨V,L,Z,U,hc,hp,hq⟩ := h.data
  refine ⟨B,MvPolynomial.C a*(x K^j*R),⟨h.monic,?_,V,MvPolynomial.C a*(x K^j*L),Z,
    MvPolynomial.C a*(x K^j*U),hc,hp,?_⟩,hb,?_⟩
  · exact ((((bound_x K (axis 1)).pow j).mul h.low).C_mul _).mono (by simp [axis])
  · linear_combination MvPolynomial.C a*x K^j*hq
  rw [entry_scale,entry_pad]

theorem Sample.scale (h : Sample P Q m N i v) (a : K) :
    Sample P (MvPolynomial.C a*Q) m N i (a*v) := by simpa using h.pad a 0

theorem Sample.pole [IsAlgClosed K] (h : Sample P Q m N i v) (hm : 0 < m) (hi : i < N) (hv : v ≠ 0) :
    ∃ (z : K) (k : ℕ) (u : K), 0 < k ∧ (border P).rootMultiplicity z = k ∧
      Value (center z P) (center z Q) k N i u ∧ u ≠ 0 := by
  obtain ⟨B,R,h,_,rfl⟩ := h
  obtain ⟨z,k,U,W,hk,_,hz,hw,hu,hn⟩ := h.pole hm hi hv
  exact ⟨z,k,_,hk,hz,⟨_,_,hw,hu,rfl⟩,hn⟩

end J2.Residue
