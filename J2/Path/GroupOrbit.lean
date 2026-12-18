module

public import J2.Path.SingleOrbit
public import J2.Poles.Nodes

/-! # Counting a single large orbit in a ramified crossing -/

@[expose] public section
noncomputable section
namespace J2.Branch
open Polynomial Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} {r s M B g u v D c k l : ℕ}

theorem group_orbit (h : Branch P Q H z g r s M B u v D c k)
    (hl : l < k) (h₀ : D < c*(l+1))
    (hc : ((Sieve.Edge.mk M B u v D c k).corners r s).all (fun t =>
      decide (t.2.sum < k+k) && t.2.all fun i => decide (i ≤ l ∨ i = k)) = true) :
    (∃ x, (GD.unitLeading (col H)).rootMultiplicity x = k) ∧
    (∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ l ∨
      (GD.unitLeading (col H)).rootMultiplicity t = k) ∧
    (group (GD.unitLeading (col H)) k).card ≤ v := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Opposite.masses_total] at hp
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  have hn : (GD.unitLeading (col H)).rootMultiplicity 0 ≤ l :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ((Cover.positive_zero h).2.trans_lt h₀))
  refine ⟨⟨x,hx x rfl⟩,?_,?_⟩
  · intro t
    by_cases ht : t = 0
    · subst t; exact .inl hn
    rw [hh.order ht]
    by_cases he : L.rootMultiplicity (t^v) ≤ l
    · exact .inl he
    have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hh.ne).mpr
      (by omega : 0 < L.rootMultiplicity (t^v)),rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hp.2 _ hm)
  apply le_trans _ ((Multiset.toFinset_card_le _).trans (card_nthRoots v (z^u)))
  apply Finset.card_le_card
  intro t ht
  have hm := (Finset.mem_filter.mp ht).2
  have hne : t ≠ 0 := by rintro rfl; omega
  apply (mem_nthRootsFinset h.edge.pos _).mpr
  by_contra he
  rw [hh.order hne] at hm
  have := Cover.two_orders hh.ne he
  omega

end J2.Branch
