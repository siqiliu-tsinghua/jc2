module

public import J2.DoubleSeven.Lone
public import J2.Poles.Rescale
public import J2.Cover.Orbit
public import J2.Path.Crossing
public import J2.MomentOrder.Group

/-! # Two or three sevenfold sites on the column of degree twenty-four -/

@[expose] public section
noncomputable section
namespace J2.Seven348
open Polynomial Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f : K[X]} {J z : K}

structure Pair (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 4 3 24 5 P Q R f J where
  leftRoot : f.rootMultiplicity 0 = 7
  rightRoot : f.rootMultiplicity 1 = 7

structure Twin (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends Pair P Q R f J where
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1

structure Triple (P Q R : Plane K) (f : K[X]) (J r : K) : Prop extends Pair P Q R f J where
  nz : r ≠ 0
  ne : r ≠ 1
  third : f.rootMultiplicity r = 7
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → t ≠ r → f.rootMultiplicity t ≤ 1

omit [CharZero K] in
theorem Pair.cases (h : Pair P Q R f J)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 7) :
    Twin P Q R f J ∨ ∃ r, Triple P Q R f J r := by
  by_cases hs : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1
  · exact .inl ⟨h,hs⟩
  push Not at hs
  obtain ⟨r,hr,hr',hh⟩ := hs
  have he := (ho r).resolve_left (by omega)
  refine .inr ⟨r,h,hr,hr',he,fun t ht ht' hn => (ho t).resolve_right (fun hv => ?_)⟩
  have hsub : ({t,r,1,0} : Finset K) ⊆ group f 7 := by
    intro i hi
    rw [mem_group (by decide : 0 < 7)]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact hv
    · exact he
    · exact h.rightRoot
    · exact h.leftRoot
  have hc := Finset.card_le_card hsub
  have hb := MomentOrder.group_bound f 7
  rw [h.degree] at hb
  simp [ht,ht',hr,hr',hn] at hc
  omega

theorem normalized (h : Data 2 3 4 3 24 5 P Q R f J) (hz : f.rootMultiplicity 0 = 7)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 7) :
    ∃ U V W : Plane K, ∃ F j, Twin U V W F j ∨ ∃ r, Triple U V W F j r := by
  by_cases hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact (DoubleSeven.Lone.impossible (m := 5) ⟨h,hz,hs⟩ rfl (by decide)).elim
  push Not at hs
  obtain ⟨b,hb,hh⟩ := hs
  have he := (ho b).resolve_left (by omega)
  obtain ⟨U,V,W,j,g⟩ := h.rescale hb (by decide) (by decide)
  refine ⟨U,V,W,_,j,Pair.cases ⟨g,?_,?_⟩ ?_⟩
  · rw [scaled_order_at hb h.monic.ne_zero,mul_zero,hz]
  · rw [scaled_order_at hb h.monic.ne_zero,mul_one,he]
  intro t
  rw [scaled_order_at hb h.monic.ne_zero]
  exact ho _

set_option maxHeartbeats 800000 in
theorem input (g : Branch P Q H z 116 2 3 92 24 4 1 4 3 7) :
    ∃ U V W : Plane K, ∃ F j, Twin U V W F j ∨ ∃ r, Triple U V W F j r := by
  obtain ⟨L,κ,ho,hz⟩ := g.positions
  have hh := g.column_positions ho
  have hc : ((Sieve.Edge.mk 92 24 4 1 4 3 7).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (g.corners ho hz)
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full g (γ := 5) rfl rfl
  let F := GD.unitLeading (col H)
  have ho' (t : K) : (F.comp (X+C (z^4))).rootMultiplicity t = F.rootMultiplicity (t+z^4) := by
    rw [order_comp d.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply normalized (d.translate (z^4))
  · rw [ho',zero_add,hh.order (pow_ne_zero 4 g.root_ne),pow_one,hz]
  intro t
  rw [ho']
  by_cases he : t+z^4 = 0
  · rw [he]
    have hn := (Cover.positive_zero g).2
    left
    change (GD.unitLeading (col H)).rootMultiplicity 0 ≤ 1
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity (t+z^4) ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t+z^4,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

end J2.Seven348
