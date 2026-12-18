module

public import J2.Fifteen378.Balance

/-! # Eliminating the width-two split by the two moment equations -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f l₀ : K[X]}
    {J : K}

open scoped Classical
variable [CharZero K] [IsAlgClosed K]

theorem integral (h : Face 2 3 12 4 15 P Q f J) (hex : ∃ z, f.rootMultiplicity z = 5)
    (hl : ∀ z, f.rootMultiplicity z = 5 ∨ f.rootMultiplicity z ≤ 2)
    (hv : AtIndex P Q 30 160 14 0)
    (hu : AtIndex P (y K*Q) 30 160 14 0) : False := by
  have hp : border P = C 1*f^2 := by rw [h.first,map_one,one_mul]
  obtain ⟨W,hW,hw⟩ := hv.root_sum (r := 2) (m := 15) hp one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  obtain ⟨Y,hY,hy⟩ := hu.root_sum (r := 2) (m := 15) hp one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have hs : group f 5 ⊆ f.roots.toFinset := Finset.filter_subset _ _
  have hz (z : K) (hz : z ∈ f.roots.toFinset) := (mem_roots h.monic.ne_zero).mp
    (Multiset.mem_toFinset.mp hz)
  have h₀ (z : K) (ht : z ∈ f.roots.toFinset) (hn : z ∉ group f 5) :
      W z = 0 ∧ Y z = 0 := by
    have hh := (hl z).resolve_left (fun e => hn ((mem_group (by decide)).mpr e))
    have hd := (GD.root_mem h.monic.ne_zero).mp ht
    refine ⟨light (G := 1) (z := z) h hd hh ?_,light h hd hh (hy z (hz z ht))⟩
    rw [one_mul]
    exact hw z (hz z ht)
  have h₁ (z : K) (ht : z ∈ group f 5) :
      4*W z^4*amplitude f 5 z = -(2*J) ∧ Y z = z*W z := by
    have he := (mem_group (by decide)).mp ht
    apply five_signal h he
    · simpa only [he] using hw z (hz z (hs ht))
    simpa only [he] using hy z (hz z (hs ht))
  refine unbalanced h.monic h.degree (by norm_num [h.jn] : -(2*J) ≠ 0) hex W
    ((Finset.sum_subset hs fun z ht hn => (h₀ z ht hn).1).trans hW) ?_ fun z ht => (h₁ z ht).1
  exact (Finset.sum_congr rfl (fun z ht => (h₁ z ht).2.symm)).trans
    ((Finset.sum_subset hs fun z ht hn => (h₀ z ht hn).2).trans hY)

theorem width_two (h : Base P Q f J) (s : Branching P Q H l₀ 2 1 12 4)
    (hex : (col H).rootMultiplicity 0 = 5 ∨ 5 ∈ Opposite.masses l₀)
    (h₀ : (col H).rootMultiplicity 0 = 5 ∨ (col H).rootMultiplicity 0 ≤ 2)
    (hl : ((Opposite.masses l₀).all fun k => decide (k = 5 ∨ k ≤ 2)) = true)
    (hv : Value P Q 30 320 46 0) (hu : Value P (y K*Q) 30 320 48 0) : False := by
  obtain ⟨α,β,L,hα,_,hf⟩ := normalized_child h.chart_zero s.tie s.cut s.split
  have hn := s.split.col_ne s.tie.bp
  have ho := s.orbits
  refine integral hf ?_ ?_ ?_ ?_
  · rcases hex with hz|hz
    · exact ⟨0,ho.order_zero.trans hz⟩
    obtain ⟨x,_,hx⟩ := Cluster.realize hn ho hz
    exact ⟨x,(GD.unit_order hn x).trans hx⟩
  · intro x
    by_cases he : x = 0
    · rwa [he,ho.order_zero]
    rw [ho.order he,pow_one]
    by_cases hx : 0 < l₀.rootMultiplicity x
    · exact of_decide_eq_true (List.all_eq_true.mp hl _ ((Opposite.masses_mem l₀).mpr
        ⟨x,(GD.root_mem ho.ne).mpr hx,rfl⟩))
    omega
  · exact (hv.next (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second (j := 14)
      (M := 160) rfl (by decide)).scale_zero hα β
  rw [mul_left_comm (y K)]
  exact (weighted_zoom s.tie hu).scale_zero hα β

end J2.Fifteen378
