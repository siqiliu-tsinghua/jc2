module

public import J2.IntegralAxis.Lower
public import J2.Cover.Orbit
public import J2.MomentOrder.Group

/-! # Counting the two- and threefold positions on the slope eleven over two -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Fives
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l : ℕ}

open scoped Classical

def Few (f : K[X]) (m n : ℕ) : Prop :=
  ∃ s : Finset K, s.card ≤ n ∧ ∀ z : K, m ≤ f.rootMultiplicity z → z ∈ s

structure Sizes (f : K[X]) : Prop where
  max : ∀ z : K, f.rootMultiplicity z ≤ 3
  two : Few f 2 4
  three : Few f 3 2

theorem few (h : Orbits f L 2 l) (h₀ : l < m) (hd : L.natDegree < m*(n+1)) :
    Few f m (n*2) := by
  let s := L.roots.toFinset.filter fun t => m ≤ L.rootMultiplicity t
  have ht := Finset.sum_le_sum_of_subset (f := fun t => L.rootMultiplicity t)
    (show s ⊆ L.roots.toFinset from Finset.filter_subset _ _)
  rw [GD.degree_sum] at ht
  have hc : s.card ≤ n := by
    by_contra! hn
    have hl : s.card*m ≤ L.natDegree := by
      rw [← smul_eq_mul,← Finset.sum_const]
      exact (Finset.sum_le_sum fun _ hs => (Finset.mem_filter.mp hs).2).trans ht
    exact hd.not_ge ((Nat.mul_le_mul_left m hn).trans (by rwa [mul_comm]))
  refine ⟨s.biUnion (fun a : K => nthRootsFinset 2 a),?_,?_⟩
  · exact (Finset.card_biUnion_le_card_mul s (fun a : K => nthRootsFinset 2 a) 2 (fun a _ =>
      (Multiset.toFinset_card_le _).trans (card_nthRoots 2 a))).trans (Nat.mul_le_mul_right _ hc)
  intro t hm
  have hn : t ≠ 0 := by rintro rfl; rw [h.order_zero] at hm; omega
  rw [h.order hn] at hm
  exact Finset.mem_biUnion.mpr ⟨t^2,Finset.mem_filter.mpr
    ⟨(GD.root_mem h.ne).mpr (by omega),hm⟩,(mem_nthRootsFinset (by decide) _).mpr rfl⟩

theorem sizes (h : Branch P Q H z 66 5 6 55 11 11 2 11 9 k)
    (hk : 2 ≤ k) (hk' : k ≤ 3) : ∃ w : K, (GD.unitLeading (col H)).rootMultiplicity w = k ∧
    Sizes (GD.unitLeading (col H)) := by
  obtain ⟨x,_,hx,hx'⟩ := Cover.orbit h
  obtain ⟨L,_,ho,_⟩ := h.positions
  have hh := h.column_positions ho
  obtain ⟨h₀,hp⟩ := Cover.positive_zero h
  rw [hh.order_zero] at h₀ hp
  refine ⟨x,hx x rfl,?_,few hh (by omega) (n := 2) (by omega),few hh (by omega) (n := 1) (by omega)⟩
  intro t
  by_cases ht : t = 0
  · rw [ht,hh.order_zero]; omega
  by_cases he : t^2 = x^2
  · rw [hx t he]; exact hk'
  have := hx' t ht he
  omega

end J2.ThreeNinetyEight.Fives
