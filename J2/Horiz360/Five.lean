module

public import J2.Horiz360.Light
public import J2.Horiz360.FiveTests
public import J2.TwoEighty.Single

/-! # Exclusion of one or two fivefold terminals over the order 44 -/

@[expose] public section
noncomputable section
namespace J2.Horiz360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open RatioMoment MomentOrder

theorem five (h : Heavy 4 5 4 3 12 5 1 1 1 P Q f J z)
    (h' : Heavy 4 5 4 3 12 5 1 2 2 P Q f J z) : False := by
  have g := h.toFace.translate z
  have ho (t : K) : (f.comp (X+C z)).rootMultiplicity t = f.rootMultiplicity (t+z) := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hz : (f.comp (X+C z)).rootMultiplicity 0 = 5 := by rw [ho,zero_add,h.root]
  by_cases hc : (group f 5).card ≤ 1
  · have hv := h.quiet (i := 6) (N := 256)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 3 4) rfl hc (by decide) (by decide) (by decide)
      (by decide +kernel)
    refine TwoEighty.alone_of_value g hz ?_ (MomentLead.quad (α := 0) (by decide))
    simpa only [pow_one,quadWeight,map_zero,zero_mul,sub_zero,sq] using
      h.value hv (by decide) (by decide) 2
  obtain ⟨x,hx,y',hy,hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
  obtain ⟨b,hb,hm⟩ : ∃ b : K, b ≠ 0 ∧ (f.comp (X+C z)).rootMultiplicity b = 5 := by
    by_cases ha : x = z
    · refine ⟨y'-z,sub_ne_zero.mpr (ha ▸ hne.symm),?_⟩
      rw [ho,sub_add_cancel]; exact (mem_group (by decide)).mp hy
    refine ⟨x-z,sub_ne_zero.mpr ha,?_⟩
    rw [ho,sub_add_cancel]; exact (mem_group (by decide)).mp hx
  have hs (t : K) (ht : t ≠ 0) (ht' : t ≠ b) :
      (f.comp (X+C z)).rootMultiplicity t ≤ 1 := by
    have hw := three_orders g.monic.ne_zero ht ht' hb.symm
    rw [hz,hm,g.degree,ho] at hw
    rw [ho]
    exact (h.masses _).resolve_right (by omega)
  obtain ⟨h₅,h₆⟩ := first_six h
  have hh : FivePair.Tests (center z P) (center z Q) := by
    refine ⟨h₅,?_,next_nine h'⟩
    intro j hj
    exact ⟨y K^j,0,by simp,fun _ => rfl,h₆ j hj⟩
  obtain ⟨_,_,_,_,_,_,ht⟩ := FivePair.PairRows.of_tests g hb hz hm hs hh
  exact ht.exclude

theorem track36 (g : Routed P Q H z 4 5 60 12 44 12 4 1 4 3 5 ⟨44,4,[]⟩) : False := by
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  have hs (a : K) (ha : a ≠ 0) : (row T).rootMultiplicity a ≤ 12 := by
    have := light t g.centered (.inr rfl) a ha
    omega
  obtain ⟨U,V,J,h,hsr⟩ := common_series g.toBranch (t.minimal.horizontal t.left)
  obtain ⟨a,_,ha,_⟩ := Cover.orbit g.toBranch
  have hl (u : K) : (GD.unitLeading (col H)).rootMultiplicity u ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity u = 5 := by
    by_cases hu : u = 0
    · rw [hu]
      have := (Cover.positive_zero g.toBranch).2
      omega
    obtain ⟨L,κ,hL,hz⟩ := g.positions
    have hh := g.column_positions hL
    rw [hh.order hu,pow_one]
    by_cases hn : L.rootMultiplicity u = 0
    · omega
    have hm := (Opposite.masses_mem L).mpr ⟨u,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
    have hc := List.all_eq_true.mp (show ((Sieve.Edge.mk 44 12 4 1 4 3 5).corners 4 5).all
        (fun t => t.2.all (fun k => decide (k ≤ 1 ∨ k = 5))) = true by decide +kernel)
      _ (g.corners hL hz)
    exact of_decide_eq_true (List.all_eq_true.mp hc _ hm)
  have hc : (group (GD.unitLeading (col H)) 5).card * 5 < 12 := by
    have := group_bound (GD.unitLeading (col H)) 5
    rw [h.degree] at this
    omega
  have hw (n : ℕ) (hn : 0 < n) :
      Control (U^n) (V^n) (n*(4*12)) (n*(4*4)) (5*4*n) := by
    exact control t (by decide) hs (t.order_zero g.centered) hn hn (by decide)
      (hsr (e := n*4+4) (by omega) (by omega)) rfl (by omega)
      (by rw [map_pow,h.first];exact (h.monic.pow _).pow _)
      (by rw [map_pow,h.first,natDegree_pow,natDegree_pow,h.degree])
  exact five ⟨h,ha a rfl,hl,hc,hw 1 (by decide)⟩ ⟨h,ha a rfl,hl,hc,hw 2 (by decide)⟩

end J2.Horiz360
