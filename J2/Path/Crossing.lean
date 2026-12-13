module

public import J2.Path.Incoming
public import J2.Cluster.Faces
public import J2.GD.Positive.Column

/-! # Both endpoint orders and the incoming lower slopes of a crossing -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite

namespace Sieve

def Edge.cornerTest (w : Edge) (r s : ℕ) (q : ℕ × List ℕ) : Bool :=
  GD.coeffDegree w.c w.D w.u q.1 ((w.M-w.B)/w.D) q.2 &&
  lowerOK q.1 (w.B-w.v*q.2.sum) &&
  Cluster.good r s w.D w.c q.1 q.2

def Edge.corners (w : Edge) (r s : ℕ) := (w.positive r s).filter (w.cornerTest r s)

def Candidate.corners (w : Candidate) := w.shape.edge.corners w.shape.r w.shape.s

def cornerCases (lo hi : ℕ) := (gdCases lo hi).filter fun w => !w.corners.isEmpty

end Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
  {z : K} {L κ : Polynomial K} {r s g M B u v D c k : ℕ}

omit [IsAlgClosed K] in
theorem Branch.segment (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ) :
    Segment P r M B ((row H).rootMultiplicity 0) (B-v*L.natDegree) u v L.natDegree ∧
      (row H).rootMultiplicity 0 < B-v*L.natDegree := by
  obtain ⟨p,q,l,ht⟩ := h.crossing.toRising.segment h.edge.primitive h.minimal h.degrees
  obtain ⟨α,_,ha,_,he,_⟩ := h.powers
  have hh := h.homogeneous
  rw [h.edge.cast_weight] at hh
  rw [h.leading_left.unique h.crossing.top] at he
  have hp := ht.row_order h.degrees.left_pos hh h.base_ne ha he
  obtain ⟨_,hs⟩ := h.row_clock
  have hd := ho.orbits.total
  rw [GD.unit_degree hs.nz,h.row_degree,hp] at hd
  have hl := Nat.mul_left_cancel h.edge.up (Nat.add_left_cancel (ht.width.symm.trans hd))
  have hq : B-v*L.natDegree = q := by rw [ht.rise,hl,Nat.add_sub_cancel]
  rw [hp,hq,← hl]
  refine ⟨ht,?_⟩
  have hm := h.row_zero
  rw [hp,h.edge.sum,Nat.sub_mul] at hm
  have hn : v*p ≤ u*p := Nat.mul_le_mul_right _ h.edge.slope.le
  have hw : D+v*p = u*q := by
    exact_mod_cast eq_sub_iff_add_eq.mp (h.edge.cast_weight.trans ht.level.symm)
  exact Nat.lt_of_mul_lt_mul_left (show u*p < u*q by omega)

theorem Branch.corners (h : Branch P Q H z g r s M B u v D c k)
    (ho : GD.Positions c D u ((M-B)/D) ((row H).rootMultiplicity 0) (row H) L κ)
    (hz : L.rootMultiplicity (z^u) = k) :
    ((row H).rootMultiplicity 0,masses L) ∈
      (Sieve.Edge.mk M B u v D c k).corners r s := by
  obtain ⟨ht,hlt⟩ := h.segment ho
  obtain ⟨_,hs⟩ := h.row_clock
  refine List.mem_filter.mpr ⟨h.positive ho hz,?_⟩
  simp only [Sieve.Edge.cornerTest,masses_total,Bool.and_eq_true]
  exact ⟨⟨ho.coeffDegree hs,ht.lowerOK h.minimal h.degrees hlt⟩,h.good ho⟩

end J2
