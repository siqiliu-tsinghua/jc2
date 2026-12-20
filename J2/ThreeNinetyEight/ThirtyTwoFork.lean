module

public import J2.ThreeNinetyEight.Table
public import J2.Cluster.Unique
public import J2.Cluster.Normalized
public import J2.Residue.OffGrid
public import J2.Residue.ChildDelay
public import J2.Poles.SplitMoments
import J2.TwoForty.Triple.Away

/-! # The two successive splittings above the thirty-twofold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.ThirtyTwo
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L : K[X]} {i j k m n : ℕ}

abbrev A (P : Plane K) := focus 1 7 64 P
abbrev B (Q : Plane K) := focus 1 7 96 Q
abbrev F (P : Plane K) := focus 5 2 36 P
abbrev G' (Q : Plane K) := focus 5 2 54 Q

structure Inner (P Q : Plane K) : Prop where
  chart : Chart P Q 2 3 52 13 18
  grid : Grid P 1 7 (-64)
  parent : Parent P 2 52 2

structure First (P Q H : Plane K) (L : K[X]) : Prop where
  chart : Chart P Q 2 3 12 2 32
  tie : Tie P Q 2 3 32 1 7
  cut : Cut 2 3 12 2 32 1 7 52 13
  split : Split P Q H 2 3 32 1 7
  zero : (col H).rootMultiplicity 0 = 18
  orbit : Orbits (unitLeading (col H)) L 7 18
  mass : masses L = [2]

theorem first (g : Chart P Q 2 3 12 2 32) : ∃ H L, First P Q H L := by
  obtain ⟨H,L,t,u,s,hz,ho,hl⟩ := unique_split g (n := 12)
    (fun _ _ h _ => h) (by decide +kernel)
    (show live 2 3 12 2 12 0 1 32 = [⟨1,7,52,13,18,[2]⟩] by decide +kernel) (by decide)
  exact ⟨H,L,g,t,u,s,hz,ho,hl⟩

theorem First.inner (h : First P Q H L) : Inner (A P) (B Q) := by
  have t := h.tie
  have u := h.cut
  have s := h.split
  obtain ⟨α,_,hα,_,hA,_⟩ := s.powers
  have hp := of_orbits (D := 52) (s.col_ne t.bp) h.chart.rp hα 0
    (centerFace_border t.first hA 0) h.orbit
  rw [h.mass] at hp
  refine ⟨?_,?_,?_⟩
  · simpa only [A,B,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.chart.child t u s 0 h.zero (by decide)
  · simpa only [A,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one P).zero_child t.first
  simpa only [A,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using! hp

omit [IsAlgClosed K] in
private theorem fixed (h : Inner P Q) (path : Shifts 2 3 13 18 P Q U V) :
    U = P ∧ V = Q := by
  induction path with
  | refl => exact ⟨rfl,rfl⟩
  | push _ t _ s hz ih =>
    obtain ⟨rfl,rfl⟩ := ih
    have hg := h.grid.pure s hz h.chart.rp h.chart.kp h.chart.first.mem
    obtain ⟨d,e,u⟩ := h.chart.cut t
    have hh := u.weight
    have := u.dp
    omega

structure Second (P Q H : Plane K) (L : K[X]) : Prop where
  chart : Chart P Q 2 3 52 13 18
  tie : Tie P Q 2 3 18 5 2
  cut : Cut 2 3 52 13 18 5 2 14 21
  split : Split P Q H 2 3 18 5 2
  zero : (col H).rootMultiplicity 0 = 0
  orbit : Orbits (unitLeading (col H)) L 2 0
  mass : masses L = [3,3,3]

theorem Inner.second (h : Inner P Q) : ∃ H L, Second P Q H L := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,g,hm⟩⟩ := h.chart.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨rfl,rfl⟩ := fixed h path
  obtain ⟨L,ho,hL⟩ := Cluster.split h' h.parent (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 52 13 2 0 1 18 = [⟨5,2,14,21,0,[3,3,3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  rw [h₀] at ho
  exact ⟨H,L,h',t,u,g,h₀,ho,hl⟩

open scoped Classical

theorem First.axis (h : First P Q H L) (hi : i ≤ 67)
    (hv : AtIndex (A P) (G*B Q) 64 384 i v) : Value (A P) (G*B Q) 36 384 i v := by
  obtain ⟨hm,hd,⟨α,hα,hp⟩,_⟩ := h.split.normalized h.tie
  have hn := h.split.col_ne h.tie.bp
  have h₀ := (unit_order hn 0).trans h.zero
  obtain ⟨w,he,hw⟩ := hv.root_sum hp hα hm hd (by decide) (by decide) (by omega)
  rw [Finset.sum_eq_single_of_mem 0 ((root_mem hm.ne_zero).mpr
    (by rw [h₀]; decide))] at he
  · have hx := hw 0 ((rootMultiplicity_pos hm.ne_zero).mp (by rw [h₀]; decide))
    rw [h₀,he] at hx
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hx
  intro a ha hne
  have ho := (root_mem hm.ne_zero).mp ha
  have h₁ := hw a ((rootMultiplicity_pos hm.ne_zero).mp ho)
  rw [h.orbit.order hne] at ho h₁
  have hx := (masses_mem L).mpr ⟨_,(root_mem h.orbit.ne).mpr ho,rfl⟩
  rw [h.mass,List.mem_singleton] at hx
  rw [hx] at h₁
  obtain ⟨_,_,ht,hb,hr⟩ := h₁
  by_contra hc
  have ht' := ht.power_weight (by decide) hb (by omega : i+2*(2*52) < 384)
    (hr.trans_ne hc) (((h.chart.focus_source h.tie h.cut).multiple G).centered a) (by decide)
  omega

end J2.ThreeNinetyEight.ThirtyTwo
