module

public import J2.Small360.Degree

/-! # How far a horizontal row may be improved in the presence of a split -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}

structure Stage (P : Plane K) (E c : ℤ) (f : K[X]) (Q : Plane K) (F B D : ℤ) where
  g : K[X]
  j : K[X]
  first : Layer 0 1 E P E f
  other : Layer 0 1 F Q B g
  jac : Layer 0 1 (E+F) (localJac E F P Q) (D+c) j
  rel : RowRel E D f j

namespace Ray
variable (h : Ray P E c f)
include h

def Follows (Q : Plane K) (F D : ℤ) :=
  h.Tracks (localJac E F P Q) (E+F-c) D

theorem observe (t : h.Follows Q F D) :
    ∃ Z l, Layer h.a h.b (E+F) (localJac E F (h.pull P) (h.pull Q)) (Z+h.a+h.d) l ∧
    E*Z = h.A*D ∧ RowRel h.A Z h.p l := by
  obtain ⟨Z,l,k,w,r⟩ := t
  refine ⟨Z,l,?_,w,r⟩
  unfold pull at k ⊢
  rw [localJac_subst_y,h.unit,mul_one,show Z+h.a+h.d = Z+h.b*(E+F-(E+F-c)) by
    rw [h.clock]
    ring]
  exact rebase k _

variable [CharZero K] [IsAlgClosed K]

theorem allowance (s : Stage P E c f Q F B D) (t : h.Follows Q F D)
    (k : Layer h.a h.b F (h.pull Q) H q) :
    E*h.d ≤ h.A*(E+B-D) ∧ E*H = h.A*B ∧
      h.A*q.natDegree = H*h.p.natDegree ∧ RowRel E B f s.g ∧
      (E*h.d < h.A*(E+B-D) → h.Tracks Q F B) := by
  obtain ⟨Z,l,j,w,r⟩ := h.observe t
  have dg := split_degree h.row h.pos h.degree h.mixed h.bp h.dp k j r
  have up := h.up s.other k dg
  have hj := j.top.le (h.row.jac_bound k)
  have he := h.ep
  have hd : E*h.d ≤ h.A*(E+B-D) := by
    linear_combination E*hj - w + up
  have hp : c < E+B-D := lt_of_mul_lt_mul_left (h.high.trans_le hd) h.pos.le
  have hs := s.first.rel s.other s.jac (by omega)
  have hq := up.antisymm (h.down s.other k hs (s.first.ne (by decide)))
  refine ⟨hd,hq,dg,hs,fun hlt => ⟨H,q,k,hq,h.row.rel k j ?_⟩⟩
  apply lt_of_mul_lt_mul_left _ he.le
  linear_combination hlt + w - hq

theorem comparison (s : Stage P E c f Q F B D) (t : h.Follows Q F D) :
    E*h.d ≤ h.A*(E+B-D) ∧ (E*h.d < h.A*(E+B-D) → h.Tracks Q F B) := by
  obtain ⟨H,q,k⟩ := layer_exists h.a h.b F (translate s.other h.shift).top.nonzero
  obtain ⟨h₁,_,_,_,h₂⟩ := h.allowance s t k
  exact ⟨h₁,h₂⟩

end Ray

end J2.Small360
