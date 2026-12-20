module

public import J2.ThreeNinetyEight.Table
public import J2.Cluster.Unique
public import J2.Cluster.Normalized
public import J2.Residue.OffGrid
public import J2.Residue.ChildDelay
public import J2.Poles.SplitMoments
import J2.TwoForty.Triple.Away

/-! # The two successive splittings above the forty-twofold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.FortyTwoFold
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L : K[X]} {i j k m n : ℕ}

abbrev A (P : Plane K) := focus 1 6 84 P
abbrev B (Q : Plane K) := focus 1 6 126 Q
abbrev F (P : Plane K) := focus 1 1 48 P
abbrev G' (Q : Plane K) := focus 1 1 72 Q

structure Inner (P Q : Plane K) : Prop where
  chart : Chart P Q 2 3 30 5 24
  grid : Grid P 1 6 (-84)
  other : Grid Q 1 6 (-126)
  parent : Parent P 2 30 3

structure First (P Q H : Plane K) (L : K[X]) : Prop where
  chart : Chart P Q 2 3 12 1 42
  tie : Tie P Q 2 3 42 1 6
  cut : Cut 2 3 12 1 42 1 6 30 5
  split : Split P Q H 2 3 42 1 6
  zero : (col H).rootMultiplicity 0 = 24
  orbit : Orbits (unitLeading (col H)) L 6 24
  mass : masses L = [3]

theorem first (g : Chart P Q 2 3 12 1 42) : ∃ H L, First P Q H L := by
  obtain ⟨H,L,t,u,s,hz,ho,hl⟩ := unique_split g (n := 12)
    (fun _ _ h _ => h) (by decide +kernel)
    (show live 2 3 12 1 12 0 1 42 = [⟨1,6,30,5,24,[3]⟩] by decide +kernel) (by decide)
  exact ⟨H,L,g,t,u,s,hz,ho,hl⟩

theorem First.inner (h : First P Q H L) : Inner (A P) (B Q) := by
  have t := h.tie
  have u := h.cut
  have s := h.split
  obtain ⟨α,_,hα,_,hA,_⟩ := s.powers
  have hp := of_orbits (D := 30) (s.col_ne t.bp) h.chart.rp hα 0
    (centerFace_border t.first hA 0) h.orbit
  rw [h.mass] at hp
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [A,B,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.chart.child t u s 0 h.zero (by decide)
  · simpa only [A,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one P).zero_child t.first
  · simpa only [B,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      (grid_one Q).zero_child t.second
  simpa only [A,focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using! hp

omit [IsAlgClosed K] in
private theorem fixed (h : Inner P Q) (path : Shifts 2 3 5 24 P Q U V) :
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
  chart : Chart P Q 2 3 30 5 24
  tie : Tie P Q 2 3 24 1 1
  cut : Cut 2 3 30 5 24 1 1 6 4
  split : Split P Q H 2 3 24 1 1
  zero : (col H).rootMultiplicity 0 = 0
  orbit : Orbits (unitLeading (col H)) L 1 0
  mass : masses L = [8,8,1,1,1,1,1,1,1,1] ∨ masses L = [8,8,8]

theorem Inner.second (h : Inner P Q) : ∃ H L, Second P Q H L := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,g,hm⟩⟩ := h.chart.resolve
  · obtain ⟨rfl,rfl⟩ := fixed h path
    exact absurd (h'.gridEnd t u he h.grid h.other) (by decide +kernel)
  obtain ⟨rfl,rfl⟩ := fixed h path
  obtain ⟨L,ho,hL⟩ := Cluster.split h' h.parent h.grid h.other t u hlt g hm
  rw [show live 2 3 30 5 3 1 6 24 =
    [⟨1,1,6,4,0,[8,8,1,1,1,1,1,1,1,1]⟩,⟨1,1,6,4,0,[8,8,8]⟩] by decide +kernel,
    List.mem_cons,List.mem_singleton,Choice.mk.injEq,Choice.mk.injEq] at hL
  rcases hL with ⟨rfl,rfl,rfl,rfl,h₀,hl⟩|⟨rfl,rfl,rfl,rfl,h₀,hl⟩ <;>
    rw [h₀] at ho
  · exact ⟨H,L,h',t,u,g,h₀,ho,.inl hl⟩
  exact ⟨H,L,h',t,u,g,h₀,ho,.inr hl⟩

open scoped Classical

theorem First.axis (h : First P Q H L) (hi : i ≤ 33)
    (hv : AtIndex (A P) (G*B Q) 84 384 i v) : Value (A P) (G*B Q) 48 384 i v := by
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
  have ht' := ht.power_weight (by decide) hb (by omega : i+2*(2*30) < 384)
    (hr.trans_ne hc) (((h.chart.focus_source h.tie h.cut).multiple G).centered a) (by decide)
  omega

end J2.ThreeNinetyEight.FortyTwoFold
