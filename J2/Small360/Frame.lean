module

public import J2.Small360.Site

/-! # The outer normalized table and its full root group -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]

structure Frame (P Q R : Plane K) (f : K[X]) (J : K) (D c B a v : ℕ) : Prop where
  setup : Setup D c B a v
  data : Data 2 3 D c B (a+6*v) P Q R f J
  origin : Origin P Q D c 5 a v
  base : f.rootMultiplicity 0 = 5
  orders : ∀ t : K, 0 < f.rootMultiplicity t → f.rootMultiplicity t = 5

set_option maxHeartbeats 1000000 in
theorem initial (g : Routed P Q H z 2 3 A B 20 5 5 1 5 4 k path) (hk : k = 2 ∨ k = 3) :
    (GD.unitLeading (col H)).rootMultiplicity 0 = 1 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 3 := by
  obtain ⟨L,κ,hp,_,hc⟩ := g.forward
  have hm : ∀ q ∈ (Sieve.Edge.mk 20 5 5 1 5 4 k).corners 2 3,
      q.2.sum = 4 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 4 := (masses_total L).symm.trans hs
  have ho := g.toBranch.column_positions hp
  rw [hd] at ho
  refine ⟨ho.order_zero,?_⟩
  intro t
  by_cases ha : t = 0
  · rw [ha,ho.order_zero]; decide
  rw [ho.order ha,pow_one]
  by_cases hn : L.rootMultiplicity t = 0
  · omega
  exact ht _ ((masses_mem L).mpr ⟨t,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)

omit [IsAlgClosed K] in
theorem parent_orders (h : PositiveSide P Q H 2 3 n A B 20 5 r v 5 D c) (hz : z ≠ 0)
    (ht : (col H).rootMultiplicity z = 5) (t : K)
    (hh : 0 < (sectionPoly H).rootMultiplicity t) : (sectionPoly H).rootMultiplicity t = 5 := by
  rw [sectionPoly,GD.unit_order h.col_ne] at hh ⊢
  by_cases he : t = 0
  · rw [he,h.col_zero]
  obtain ⟨L,hL⟩ := h.col_supported.orbits h.vp' h.col_ne
  have hd := hL.total
  rw [h.col_degree,h.col_zero,h.rise] at hd
  have hd' : 5 = L.natDegree := Nat.mul_left_cancel h.vp' (Nat.add_left_cancel hd)
  rw [hL.order hz] at ht
  rw [hL.order he] at hh ⊢
  by_cases ha : t^v = z^v
  · exact ha ▸ ht
  have := Cover.two_orders hL.ne ha
  omega

theorem frame_of_orders (g : Routed P Q H z 2 3 A B 20 5 5 1 5 4 k path) (hk : k = 2 ∨ k = 3)
    (s : PositiveSide P Q T 2 3 (A+B) A B 20 5 r v l D c)
    (ho : ∀ t : K, 0 < (sectionPoly T).rootMultiplicity t → (sectionPoly T).rootMultiplicity t = 5)
    (h : Setup D c B a v) (hr : r = v*5+a) (hγ : (a+6*v) = r+v) (he : D+v*(A+B) = B*(a+6*v)) :
    ∃ U V R : Plane K, ∃ f J, Frame U V R f J D c B a v := by
  obtain ⟨α,β,J,hα,_,p⟩ := s.coordinates
  let U := MvPolynomial.C α*reindex (mixed r v) (↑(2*D:ℕ)) 1 P
  let V := MvPolynomial.C β*reindex (mixed r v) (↑(3*D:ℕ)) 1 Q
  have hU := (Cover.level hγ he s.degrees.left s.first.bound).C_mul α
  have hV := (Cover.level hγ he s.degrees.right s.second.bound).C_mul β
  have hm : MonicY U (2*B) := by
    refine ⟨hU.axis_of_level (by have := h.ap; omega),?_⟩
    have hd : ((GD.unitLeading (col T))^2).natDegree = 2*B := by rw [natDegree_pow,p.degree]
    change Bound (dir 1 (a+6*v)) _ ((↑(2*B:ℕ))*(↑(a+6*v:ℕ):ℤ)) at hU
    rw [hU.slice_corner,p.first,← hd,coeff_natDegree,(p.monic.pow 2).leadingCoeff,map_one]
  obtain ⟨R,htab⟩ := table hm (by have := h.level; omega) (by have := h.ap; omega : 0 < a+6*v) hU hV
  obtain ⟨hz,h'⟩ := initial g hk
  exact ⟨U,V,R,_,J,h,p.withTable htab,connect g.toBranch s p hα hr h.cut h.heavy
    (by decide) hz h',(GD.unit_order s.col_ne _).trans s.col_zero,ho⟩

theorem frame_of (g : Routed P Q H z 2 3 A B 20 5 5 1 5 4 k path) (hk : k = 2 ∨ k = 3)
    (s : PositiveSide P Q T 2 3 (A+B) A B 20 5 r v 5 D c)
    (hw : w ≠ 0) (ht : (col T).rootMultiplicity w = 5)
    (h : Setup D c B a v) (hr : r = v*5+a) (hγ : 19 = r+v) (he : D+v*(A+B) = B*19) :
    ∃ U V R : Plane K, ∃ f J, Frame U V R f J D c B a v := by
  have e : 19 = a+6*v := by omega
  rw [e] at hγ he
  exact frame_of_orders g hk s (parent_orders s hw ht) h hr hγ he

end J2.Small360
