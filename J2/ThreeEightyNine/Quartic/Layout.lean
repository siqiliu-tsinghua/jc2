module

public import J2.ThreeEightyNine.Quartic.Front
public import J2.ClockReduction.Lagrange

/-! # The three sets of sites of the signed clock -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Polynomial ClockReduction

variable {K ι : Type*} [Field K]

open scoped Classical

structure Layout (s t : Finset ι) (o : ι) (w : ι → ℤ) : Prop where
  count : s.card = 22
  four : t.card = 4
  sub : t ⊆ s
  light : o ∈ s
  outside : o ∉ t
  single : w o = -1
  heavy : ∀ i ∈ t, w i = 13
  other : ∀ i ∈ s, i ≠ o → i ∉ t → w i = -3

variable {s t : Finset ι} {o : ι} {w : ι → ℤ} {x : ι → K} {c : K}

theorem Layout.split (q : Layout s t o w) :
    ∃ u : Finset ι, u.card = 17 ∧ Disjoint t u ∧
      (∀ i ∈ u, w i = -3) ∧ o ∉ t ∪ u ∧ s = insert o (t ∪ u) := by
  have hs : t ⊆ s.erase o := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun h => q.outside (h ▸ hi),q.sub hi⟩
  refine ⟨s.erase o \ t,?_,Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi,?_,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset hs,Finset.card_erase_of_mem q.light,q.four,q.count]
  · intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hi
    exact q.other i h hne hn
  · rw [Finset.union_sdiff_of_subset hs]
    exact Finset.notMem_erase _ _
  · rw [Finset.union_sdiff_of_subset hs,Finset.insert_erase q.light]

private theorem numerator_same {a : ℤ} (x : ι → K) (hw : ∀ i ∈ t, w i = a) :
    numerator t x w = C (a:K) * derivative (sites t x) := by
  induction t using Finset.induction_on with
  | empty => simp [numerator,sites]
  | @insert i t hi ih =>
    rw [numerator_insert x w hi,sites_insert x hi,derivative_mul,hw i (by simp),
      ih (fun j hj => hw j (Finset.mem_insert_of_mem hj)),map_sub,derivative_X,derivative_C]
    ring

theorem Layout.clock (q : Layout s t o w) (hx : Set.InjOn x s) (h0 : x o = 0)
    (h : Signed s x w c (C 1)) :
    ∃ G : K[X], G.Monic ∧ G.natDegree = 17 ∧ front (sites t x) G = C c := by
  obtain ⟨u,hu,hdu,hwu,hno,hs⟩ := q.split
  refine ⟨sites u x,sites_monic ..,(sites_degree ..).trans hu,?_⟩
  have hn := h.numerator_eq hx (by rw [q.count]; decide)
  rw [hs,numerator_insert x w hno,numerator_union x w hdu,
    numerator_same x q.heavy,numerator_same x hwu,h0,q.single] at hn
  have hh : sites (t ∪ u) x = sites t x * sites u x := Finset.prod_union hdu
  rw [hh] at hn
  rw [← hn,front]
  push_cast
  simp only [map_zero,map_neg,map_one]
  ring

theorem expand (ht : t.card = 4) (x : ι → K) :
    ∃ u v z, sites t x = monicFour (-(∑ i ∈ t, x i)) u v z := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp ht
  refine ⟨x a*x b+x a*x c+x a*x d+x b*x c+x b*x d+x c*x d,
    -(x a*x b*x c+x a*x b*x d+x a*x c*x d+x b*x c*x d),x a*x b*x c*x d,?_⟩
  simp [sites,monicFour,hab,hac,had,hbc,hbd,hcd]
  ring

end J2.ThreeEightyNine.Quartic
