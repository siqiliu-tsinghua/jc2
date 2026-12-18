module

public import J2.Seven360.Side.Ramified
public import J2.Residue.FirstIndex
public import J2.Residue.RamifiedGap
public import J2.Seven360.Leading

/-! # Passage to the ramified inner moments -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open Cluster

variable {α β : K} {v : ℕ}

structure Passage (P Q U V : Plane K) (b v d : ℕ) (α β : K) : Prop where
  left : Bound (inward 1 1) P (-↑(2*b:ℕ))
  right : Bound (inward 1 1) Q (-↑(3*b:ℕ))
  first : MvPolynomial.C α*focus 1 1 (2*b) P = ramify v U
  second : MvPolynomial.C β*focus 1 1 (3*b) Q = ramify v V
  quiet : Quiet P Q b d
  unit : α ≠ 0
  unit' : β ≠ 0
  ram : 0 < v
  size : 0 < b
  precision : 5*b+v*100+6 ≤ 400

omit [IsAlgClosed K] [CharZero K] in
theorem Passage.drop (t : Passage P Q U V b v d α β)
    (ht : AtIndex P ((y K-MvPolynomial.C z*x K)^j*Q) 48 400 i a)
    (hl : i ≤ d) (hj : j ≤ 6) (ha : a ≠ 0 ∨ b+1+j ≤ i) :
    b+1+j ≤ i ∧ AtIndex (ramify v U)
      (ramify v (vertical ((X-C z)^j)*V)) (2*b) (v*100) (i-(b+1+j)) (β/α*a) := by
  have hn := t.precision
  have hb := t.size
  have hh : zoom 1 1 ((y K-MvPolynomial.C z*x K)^j*Q) =
      x K^(j+3*b)*(vertical ((X-C z)^j)*focus 1 1 (3*b) Q) := by
    have hq := t.right
    rw [map_mul,zoom_eq hq,focus,Nat.cast_one,one_mul]
    simp only [zoom,map_pow,map_sub,map_mul,subst_C,subst_x,subst_y,pow_one,vertical_X,
      vertical_C,pow_add]
    rw [show x K*y K-MvPolynomial.C z*x K = x K*(y K-MvPolynomial.C z) by ring,mul_pow]
    ring
  have hx := t.quiet hl ht
  have h₁ : b+1+j ≤ i := by
    rcases ha with h|h
    · have := hx.zoom_min h (by omega) (by decide) (by decide)
        (by simpa using t.left) (show x K^(j+3*b) ∣ _ from ⟨_,hh⟩) (by omega)
      omega
    exact h
  have hr := hx.zoom_to (by omega) (by decide) (by decide) (by simpa using t.left)
    hh (j := i-(b+1+j)) (M := v*100) (by omega) (by omega)
  refine ⟨h₁,?_⟩
  rw [← t.first,map_mul,← t.second,
    show ramify v (vertical ((X-C z)^j)) = vertical ((X-C z)^j) by
      simp only [map_pow,map_sub,vertical_X,vertical_C,ramify_y,ramify_C],mul_left_comm]
  exact hr.scale t.unit β

end Side

end J2.Seven360
