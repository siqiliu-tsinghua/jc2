module

public import J2.Moment.SecondPoint
public import J2.Moment.Three

/-! # Three consecutive local residues and translation of their determinant -/

@[expose] public section
noncomputable section
namespace J2.Hankel
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T U V Z : Plane K}
    {i j k m n N E F a b l : ℕ} {c : ℤ} {z : K}
    {f g h p q r u v w : K[X]}

def det (f g h : K[X]) := f*h-g*g

/-- One residue read exactly from a finite principal part. -/
def Read (P Q B : Plane K) (m N : ℕ) (f : K[X]) : Prop :=
  ∃ R, Piece P Q B R m N ∧ slice R (m-1) = f

structure Triple (P Q B : Plane K) (m N : ℕ) (f g h : K[X]) : Prop where
  zero : Read P Q B m N f
  one : Read P (y K*Q) B m N g
  two : Read P (y K*(y K*Q)) B m N h

theorem Read.swap (t : Read P Q B m N f) (s : Read P S D m N g)
    (e : border B = border D) : Read P Q D m N f := by
  obtain ⟨R,t,rfl⟩ := t
  obtain ⟨U,s,_⟩ := s
  exact ⟨_,replace_factor t s e,rfl⟩

theorem Read.add (t : Read P Q B m N f) (s : Read P S B m N g) :
    Read P (Q+S) B m N (f+g) := by
  obtain ⟨R,t,rfl⟩ := t
  obtain ⟨U,s,rfl⟩ := s
  exact ⟨_,t.plus s rfl,slice_add ..⟩

theorem Read.scale (t : Read P Q B m N f) (z : K) :
    Read P (MvPolynomial.C z*Q) B m N (C z*f) := by
  obtain ⟨R,t,rfl⟩ := t
  refine ⟨MvPolynomial.C z*R,?_,slice_scale ..⟩
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := t.data
  refine ⟨t.monic,t.low.C_mul _,V,MvPolynomial.C z*H,Z,MvPolynomial.C z*T,hc,hp,?_⟩
  linear_combination MvPolynomial.C z*hq

theorem Read.centered (t : Read P Q B m N f) (hm : 0 < m) (z : K) :
    Read (center z P) (center z Q) (center z B) m N f := by
  obtain ⟨R,t,rfl⟩ := t
  exact ⟨_,t.shift z,by ext i; rw [slice_coeff,slice_coeff,shift_entry t.low hm]⟩

theorem Triple.centered (t : Triple P Q B m N f g h) (hm : 0 < m) (z : K) :
    ∃ g' h', Triple (center z P) (center z Q) (center z B) m N f g' h' ∧
      det f g' h' = det f g h := by
  have hz := t.zero.centered hm z
  have ho := t.one.centered hm z
  have ht := t.two.centered hm z
  have hu := ho.add (hz.scale (-z))
  have hv := ht.add ((ho.add hu).scale (-z))
  refine ⟨g+C (-z)*f,h+C (-z)*(g+(g+C (-z)*f)),⟨hz,?_,?_⟩,?_⟩
  · convert hu using 2
    simp only [map_mul,center,subst_y,map_neg]
    ring
  · convert hv using 2
    simp only [map_mul,center,subst_y,map_neg]
    ring
  · unfold det
    ring

end J2.Hankel
