module

public import J2.Seventeen.Moments
public import J2.Residue.DeepSharp
public import J2.Residue.Linear
public import J2.Residue.LinearWeight

/-! # Reading the same numerator in both directions at degree 48 -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial Residue Seventeen

variable {K : Type*} [Field K] {P Q R G T : Plane K} {H : K[X]}
    {v w a b c d J z : K} {i j k l m n : ℕ} {M : ℕ → ℕ → K}

/-- Record the residue with the full monic factor on the special fibre.
The prepared factor may differ from the original denominator. -/
def Read (P Q : Plane K) (i : ℕ) (v : K) : Prop :=
  ∃ B R, Piece P Q B R 48 160 ∧ border B = border P ∧ entry R i 47 = v

theorem Read.add (h : Read P Q i v) (g : Read P T i w) :
    Read P (Q+T) i (v+w) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨D,S,g,hd,rfl⟩ := g
  exact ⟨B,_,h.plus g (hb.trans hd.symm),hb,entry_add ..⟩

theorem Read.pad (h : Read P Q i v) (a : K) (j : ℕ) :
    Read P (MvPolynomial.C a*(x K^j*Q)) (i+j) (a*v) := by
  obtain ⟨B,R,h,hb,rfl⟩ := h
  obtain ⟨V,L,Z,U,hc,hp,hq⟩ := h.data
  refine ⟨B,MvPolynomial.C a*(x K^j*R),⟨h.monic,?_,V,MvPolynomial.C a*(x K^j*L),Z,
    MvPolynomial.C a*(x K^j*U),hc,hp,?_⟩,hb,?_⟩
  · exact ((((bound_x K (axis 1)).pow j).mul h.low).C_mul _).mono (by simp [axis])
  · linear_combination MvPolynomial.C a*x K^j*hq
  rw [entry_scale,entry_pad]

theorem Read.scale (h : Read P Q i v) (a : K) :
    Read P (MvPolynomial.C a*Q) i (a*v) := by simpa using h.pad a 0

theorem Read.pole [IsAlgClosed K] (h : Read P Q i v) (hi : i < 160) (hv : v ≠ 0) :
    ∃ (z : K) (k : ℕ) (u : K), 0 < k ∧ (border P).rootMultiplicity z = k ∧
      Value (center z P) (center z Q) k 160 i u ∧ u ≠ 0 := by
  obtain ⟨B,R,h,_,rfl⟩ := h
  obtain ⟨z,k,U,W,hk,_,hz,hw,hu,hn⟩ := h.pole (by decide) hi hv
  exact ⟨z,k,_,hk,hz,⟨_,_,hw,hu,rfl⟩,hn⟩

theorem forward (h : Moments 24 1 P Q M) (i j : ℕ) :
    Read P (y K^j*Q) i (M i j) := by
  obtain ⟨R,t,he⟩ := h j
  exact ⟨P,R,t.forward _,rfl,he i⟩

def Row (P Q G : Plane K) (i : ℕ) (f : ℕ → K) : Prop :=
  ∀ j : ℕ, Read P ((y K^j*G)*Q) (i+j) (f j)

theorem backward (h : Moments 24 1 P Q M) (hQ : Level (dir 1 1) Q 72)
    (he : i+k = 25) :
    Row (invert 1 48 P) (invert 1 72 Q) 1 k (M i) := by
  intro j
  obtain ⟨R,t,hr⟩ := h j
  have hb : Bound (dir 1 (↑(1:ℕ))) (y K^j) (j:ℤ) := by simpa using (bound_y K (dir 1 1)).pow j
  have hp : invert 1 (j+72) (y K^j*Q) = y K^j*invert 1 72 Q := by
    change Bound (dir 1 (↑(1:ℕ))) Q (↑(72:ℕ)*(↑(1:ℕ):ℤ)) at hQ
    unfold invert
    rw [Nat.cast_add,add_mul]
    rw [show (↑j:ℤ)*↑(1:ℕ) = j by simp,hb.reindex_mul hQ]
    congr 1
    simpa using reindex_ypow K (dir 1 1) j
  have g := t.reverse 160
  rw [hp] at g
  rw [mul_one]
  exact ⟨_,_,g,rfl,(t.reverse_entry (i := i) (by omega)).trans (hr i)⟩

end J2.LongSeventeen
