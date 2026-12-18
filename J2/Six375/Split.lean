module

public import J2.Six375.Pair
public import J2.Cluster.Unique
public import J2.Residue.Descend

/-! # Two cubic orbits at the shifted slope seven thirds -/

@[expose] public section
noncomputable section
namespace J2.Six375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G R : Plane K} {z w v J : K} {f : K[X]} {i : ℕ}

structure Opening (P Q H : Plane K) : Prop where
  base : Chart P Q 4 5 15 4 6
  tie : Tie P Q 4 5 6 7 3
  cut : Cut 4 5 15 4 6 7 3 3 5
  split : Split P Q H 4 5 6 7 3
  simple : ∀ z : K, (col H).rootMultiplicity z ≤ 1

theorem opening (h : Chart P Q 4 5 15 4 6) :
    ∃ U V H, Shifts 4 5 4 6 P Q U V ∧ Opening U V H := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 15) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 4 5 15 4 15 0 1 6 = [⟨7,3,3,5,0,[1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  refine ⟨_,_,_,path,g,t,c,s,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz,h₀]; decide
  rw [← GD.unit_order (s.col_ne t.bp),ho.order hz]
  by_contra! hx
  have hh := (Opposite.masses_mem L).mpr ⟨z^3,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  simp [hl] at hh
  omega

open OneThirtyTwo (two_orbits)

theorem Opening.nonzero (h : Opening P Q H) (hv : Value Q (P^2) 30 256 48 0) : False := by
  classical
  have t := h.tie
  have hH := h.split
  have hs : (col H).Separable :=
    (nodup_roots_iff_of_splits (hH.col_ne t.bp) (IsAlgClosed.splits _)).mp
      (Multiset.nodup_iff_count_le_one.mpr (by intro z; rw [count_roots]; exact h.simple z))
  obtain ⟨S,hS,_⟩ := h.base.clock t h.cut hH
  obtain ⟨u,v,D,hu,hw,hd,huv,he,hf⟩ := two_orbits hS (hH.degree t.bp) hs (by
    intro i h₀ h₃ h₆
    by_contra hn
    have hm := hH.column_class t.coprime hn
    have hl := Polynomial.le_natDegree_of_ne_zero hn
    rw [hH.degree t.bp] at hl
    unfold Nat.ModEq at hm
    omega)
  rw [hf] at hs
  have hcop := hs.of_mul_right.isCoprime
  obtain ⟨α,β,hα,hβ,hp,hq⟩ := hH.powers
  obtain ⟨B,W,hT,hr⟩ := hv.next_power (j := 11) (M := 128) (by decide) t.ap t.bp
    t.first t.second (by decide) (by decide)
  obtain ⟨J,hn,hJ⟩ := Cluster.source h.base t h.cut
  refine no_pair hu hw huv he hcop (mul_ne_zero hα (pow_ne_zero 4 hd))
    (mul_ne_zero hβ (pow_ne_zero 5 hd)) hn ?_ ?_ hJ hT hr
  · have hl := t.first.border_reindex 1
    rw [show face _ _ _ = _ from hp,map_mul,map_pow,col_C,hf,mul_pow] at hl
    rw [focus,hl,map_mul,map_pow,mul_assoc]
  · have hl := t.second.border_reindex 1
    rw [show face _ _ _ = _ from hq,map_mul,map_pow,col_C,hf,mul_pow] at hl
    rw [focus,hl,map_mul,map_pow,mul_assoc]

end J2.Six375
