module

public import J2.ThreeEightyFour.AtlasQuarters
public import J2.Cover.Cyclic
public import J2.Poles.Nodes
import J2.Cover.Recover
import J2.Cover.Representatives
import J2.Residue.ConjugatePair
import J2.Residue.ScaleZero
import J2.Poles.TwoContributors
import J2.Poles.Angle
import J2.Poles.NestedSplit
import J2.Residue.RootSum

/-! # Moments and the cubic law on the quotient by the fourth roots of unity -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

variable {l : List ℕ}

structure Stage (P Q : Plane K) (f L : K[X]) (J : K) (l : List ℕ) : Prop extends
    Face 2 3 8 7 24 P Q f J where
  orbit : Orbits f L 4 0
  orders : Opposite.masses L = l
  gridP : Character 3 4 0 P
  gridQ : Character 3 4 0 Q
  site : AtIndex P Q 48 2048 11 0

theorem stage (h : Remaining P Q f a b J)
    (d : FourFork (center a P) (center a Q) U V H L l) :
    ∃ α β J' : K, α ≠ 0 ∧ β ≠ 0 ∧
      Stage (MvPolynomial.C α*focus 5 4 48 U) (MvPolynomial.C β*focus 5 4 72 V)
        (GD.unitLeading (col H)) L J' l := by
  obtain ⟨α,β,J',hα,hβ,hf⟩ := normalized_child d.chart d.tie d.cut d.split
  exact ⟨α,β,J',hα,hβ,hf,d.orbits,d.orders,
    (d.tie.first.focus_character_of_dvd d.tie.bp (by decide : 4 ∣ 5+3) (by dsimp; decide)).scale α,
    (d.tie.second.focus_character_of_dvd d.tie.bp (by decide : 4 ∣ 5+3) (by dsimp; decide)).scale β,
    (first_site h d).scale_zero hα β⟩

open scoped Classical

theorem Stage.amplitudes (h : Stage P Q f L J l) :
    ∃ w : K → K, (∑ a ∈ L.roots.toFinset, w a) = 0 ∧
      ∀ z ∈ f.roots.toFinset,
        Value (center z P) (center z Q) (2*f.rootMultiplicity z) 2048 11 (w (z^4)) := by
  obtain ⟨u,hs,hu⟩ := h.site.root_sum (r := 2) (m := 24) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have nz (x : K) (hx : x ∈ f.roots.toFinset) : x ≠ 0 := by
    rintro rfl
    rw [GD.root_mem h.monic.ne_zero,h.orbit.order_zero] at hx
    exact (lt_irrefl _) hx
  have eq (x : K) (hx : x ∈ f.roots.toFinset) (y : K) (hy : y ∈ f.roots.toFinset)
      (he : y^4 = x^4) : u x = u y := by
    have hv := hu y ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hy))
    rw [h.orbit.order (nz _ hy),he,← h.orbit.order (nz _ hx)] at hv
    exact agree h.gridP h.gridQ (by decide) (a := 3) (by decide) (by decide)
      (Nat.mul_pos (by decide) ((GD.root_mem h.monic.ne_zero).mp hx)) (by decide)
      (nz _ hx) he (hu x ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx))) hv
  obtain ⟨g,hg,hm,h₀⟩ := h.orbit.zero_sum hs eq
  refine ⟨fun a => u (g a),h₀,?_⟩
  intro z hz
  have ha := (GD.root_mem h.monic.ne_zero).mp hz
  rw [h.orbit.order (nz _ hz)] at ha
  have he := eq z hz _ (hm _ ((GD.root_mem h.orbit.ne).mpr ha)) (hg _)
  dsimp only
  rw [← he]
  exact hu z ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))

theorem Stage.cube (h : Stage P Q f L J l) (hz : f.rootMultiplicity z = 2)
    (hv : Value (center z P) (center z Q) 4 2048 11 v)
    {T : K[X]} (he : f = (X-C z)^2*T) (hn : T.eval z ≠ 0) :
    6*v^3*(T.eval z)^2 = -J := by
  obtain ⟨A,B,R,hu,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 11) (b := 3) (d := 2)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) he hv
  have hx := hu.double hn hd hr ht
  norm_num at hx
  linear_combination 2/3*hx

omit [CharZero K] [IsAlgClosed K] in
theorem count_group (L : K[X]) (k : ℕ) :
    (group L k).card = ((Opposite.masses L).map (fun n => if n = k then 1 else 0)).sum := by
  rw [Opposite.masses_sum,← Finset.sum_filter]
  simp [group]

theorem Stage.support (h : Stage P Q f L J l) (hl : ∀ n ∈ l, n ≤ 2)
    {u : K → K} (hu : ∀ z ∈ f.roots.toFinset,
      Value (center z P) (center z Q) (2*f.rootMultiplicity z) 2048 11 (u (z^4)))
    (ha : a ∈ L.roots.toFinset) : u a ≠ 0 ↔ a ∈ group L 2 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 4)
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
    subst a
    exact h.orbit.nz ((mem_roots h.orbit.ne).mp (Multiset.mem_toFinset.mp ha))
  have he := (h.orbit.order hn).trans (congrArg L.rootMultiplicity hz)
  have hp := (GD.root_mem h.orbit.ne).mp ha
  have hd := hl _ (h.orders ▸ (Opposite.masses_mem L).mpr ⟨a,ha,rfl⟩)
  have hv := hu z ((GD.root_mem h.monic.ne_zero).mpr (by omega))
  rw [hz] at hv
  rw [mem_group (by decide),← he]
  constructor
  · intro hh
    by_contra hne
    exact hh (h.light_through (l := 1) (n := 11) (by omega) (by omega)
      (by decide) (by decide) (by decide) le_rfl hv)
  intro hx hu₀
  obtain ⟨T,hT,ht⟩ := order_factor h.monic.ne_zero z
  rw [hx] at hT hv
  have hc := h.cube hx hv hT ht
  rw [hu₀,zero_pow (by decide),mul_zero,zero_mul] at hc
  exact h.jn (neg_eq_zero.mp hc.symm)

theorem Stage.one_double (h : Stage P Q f L J [2,1,1,1,1]) : False := by
  obtain ⟨u,hs,hu⟩ := h.amplitudes
  have ht {x : K} := h.support (a := x) (by simp) hu
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp
    (show (group L 2).card = 1 by rw [count_group,h.orders]; decide)
  have hx : a ∈ group L 2 := by simp [ha]
  have hy := (Finset.mem_filter.mp hx).1
  apply (ht hy).mpr hx
  rw [← hs]
  symm
  refine Finset.sum_eq_single_of_mem a hy ?_
  intro z hz hne
  by_contra hn
  exact hne (Finset.mem_singleton.mp (ha ▸ (ht hz).mp hn : z ∈ ({a} : Finset K)))

end J2.ThreeEightyFour.Atlas
