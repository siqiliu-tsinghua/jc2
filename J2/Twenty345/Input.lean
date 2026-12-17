module

public import J2.Poles.FiveClock
public import J2.Poles.DoubleMoments
public import J2.Cover.Full
public import J2.Cover.Masses
public import J2.MomentOrder.Ceiling

/-! # Four or more triple roots on the column of degree twenty -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Residue Poles Opposite
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H G : Plane K} {f : K[X]} {z J v : K} {i j k : ℕ}

structure Input (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 2 3 5 4 20 6 P Q R f J where
  zero : f.rootMultiplicity 0 = 1
  upper : ∀ t, f.rootMultiplicity t ≤ 3
  law : PowerMoments f 3 7 3
  lower : 4 ≤ (group f 3).card

abbrev Twenty (P Q R : Plane K) (f : K[X]) (J : K) :=
  Data 2 3 5 4 20 6 P Q R f J

theorem early (h : Twenty P Q R f J) (ht : ∀ t, f.rootMultiplicity t ≤ 3)
    (hi : i < 7) (hh : i < 6 ∨ ∀ t, f.rootMultiplicity t ≤ 2)
    (hw : AtIndex P (G*Q) 40 128 i v) : v = 0 := by
  obtain ⟨w,he,hv⟩ := AtIndex.root_sum (r := 2) (m := 20) hw (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [← he]
  apply Finset.sum_eq_zero
  intro t hx
  have hm := (GD.root_mem h.monic.ne_zero).mp hx
  have hl := hv t ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  have := ht t
  by_cases ha : f.rootMultiplicity t = 3
  · rw [ha] at hl
    have hi' := hh.resolve_right (fun e => by have := e t; omega)
    exact weight_early (h.chart ha (by decide)) (a := 3) (b := 2)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hl
  by_cases hb : f.rootMultiplicity t = 2
  · rw [hb] at hl
    exact weight_early (h.chart hb (by decide)) (a := 7) (b := 3)
      (by decide +kernel) (by decide) rfl (by omega) (by decide) hl
  rw [show f.rootMultiplicity t = 1 by omega] at hl
  exact h.toFace.five_early hi.le hl

theorem tests (h : Twenty P Q R f J) (ht : ∀ t, f.rootMultiplicity t ≤ 3)
    (hi : i ≤ 7) (hh : i ≤ 6 ∨ ∀ t, f.rootMultiplicity t ≤ 2)
    (hj : j+1+20 < 4*i) : Test P Q 40 128 i j := by
  apply Test.plain
  rw [← vertical_X,← map_pow]
  refine MomentOrder.top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 230) rfl (F' := 345) rfl (by decide) (natDegree_X_pow j)
    (monic_X_pow j) (by omega) ?_
  intro p hp l hl
  refine ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => early h ht (by omega) ?_⟩
  exact hh.imp_left (by omega)

theorem gate (h : Twenty P Q R f J) (hz : f.rootMultiplicity 0 = 1)
    (ht : ∀ t, f.rootMultiplicity t ≤ 3) (ha : ∃ t, 2 ≤ f.rootMultiplicity t) :
    Input P Q R f J := by
  have hl : PowerMoments f 3 7 3 := h.toFace.five_three_of_tests (by decide) ht
    (fun j hj => tests h ht (by decide) (.inl le_rfl) (by omega))
  refine ⟨h,hz,ht,hl,hl.count (by decide) ?_⟩
  by_contra hn
  have h₂ (t : K) : f.rootMultiplicity t ≤ 2 := by
    have := ht t
    by_contra! hh
    exact hn ⟨t,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
  obtain ⟨t,hu⟩ := ha
  obtain ⟨S,hc⟩ := h.clock
  have hd : PowerMoments f 2 3 7 := h.toFace.five_two_of_tests (by decide) h₂
    (fun j hj => tests h ht le_rfl (.inr h₂) (by omega))
  exact hd.no_doubles h.monic hc (by decide) (by rw [h.degree]; decide) hz h₂
    ⟨t,(mem_group (by decide : 0 < 2)).mpr (le_antisymm (h₂ t) hu)⟩

set_option maxHeartbeats 2000000 in
theorem input (g : Branch P Q H z 115 2 3 95 20 5 1 5 4 k) (hk : k = 2 ∨ k = 3) :
    ∃ U V W J, Input U V W (GD.unitLeading (col H)) J := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  obtain ⟨L,κ,hp,hz⟩ := g.positions
  have hc := g.corners hp hz
  have hm : ∀ q ∈ (Sieve.Edge.mk 95 20 5 1 5 4 k).corners 2 3,
      q.2.sum = 19 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 19 := (masses_total L).symm.trans hs
  have ho := g.column_positions hp
  rw [hd] at ho
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := ho.order_zero
  refine ⟨U,V,R,J,gate h h₀ ?_ ?_⟩
  · intro a
    by_cases ha : a = 0
    · rw [ha,h₀]; decide
    rw [ho.order ha,pow_one]
    by_cases hn : L.rootMultiplicity a = 0
    · omega
    exact ht _ ((masses_mem L).mpr ⟨a,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  refine ⟨z^5,?_⟩
  rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz]
  omega

end J2.Twenty345
