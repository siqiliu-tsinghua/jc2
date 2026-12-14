module

public import J2.TwoThirtyOne.Weight
public import J2.Residue.UnitKill
public import J2.Approx.Row

/-! # The diagonal split kills the quartic moment -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f : Polynomial K} {J z : K}

omit [CharZero K] [IsAlgClosed K] in
private theorem full_point {p : Polynomial K} (hd : p.natDegree = 18) :
    ∃ b : K, ∀ z : K, p.rootMultiplicity z = 18 → z = b := by
  by_cases ht : ∃ b, p.rootMultiplicity b = 18
  · obtain ⟨b,hb⟩ := ht
    refine ⟨b,fun z hz => ?_⟩
    by_contra hn
    have hp : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
    have := other_order hp hb hn
    omega
  exact ⟨0,fun z hz => (ht ⟨z,hz⟩).elim⟩

theorem cancel_split {a : K} (hs : RationalSource P Q 36 42 (-1))
    (hd : (border P).natDegree = 54) (ha : a ≠ 0)
    (h₀ : (border P).rootMultiplicity 0 = 36)
    (h₁ : (border P).rootMultiplicity a = 18)
    (hp : Bound (inward 1 1) (center 0 P) (-36))
    (hq : Bound (inward 1 1) (center a P) (-18)) :
    ∃ d : K, ∀ S, Piece P (backward a d*Q) P S 54 100 → entry S 9 53 = 0 := by
  have hn : border P ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  have hu := (row_center_starts hn h₁).column_degree (by decide : 0 < 1) (by decide : 0 < 1) hq
  obtain ⟨b,hb⟩ := full_point hu
  refine ⟨a*(1-b),?_⟩
  intro S hh
  by_contra he
  obtain ⟨z,k,U,V,hk,_,hz,hv,hU,hV⟩ := hh.pole (by decide) (by decide : 9 < 100) he
  rw [map_mul] at hv
  by_cases h : z = 0
  · subst z
    rw [h₀] at hz
    subst k
    obtain ⟨W,hW⟩ := back_zero a (a*(1-b))
    exact hV (hv.unit_kill hk hU (hs.centered 0) (by decide) (by decide) hp hW
      (l := 41) rfl (by decide) (.inl (by decide)))
  by_cases h' : z = a
  · subst z
    rw [h₁] at hz
    subst k
    obtain ⟨W,hW,hZ⟩ := back_other a b
    apply hV (hv.unit_kill hk hU (hs.centered a) (by decide) (by decide) hq hW
      (l := 25) rfl (by decide) (.inr ⟨by decide,?_⟩))
    intro t
    exact ⟨(order_le_degree _ t).trans_eq hu,fun ht => by rw [hb _ ht,hZ]⟩
  have := three_orders hn h h' ha.symm
  omega

def Test (P Q : Plane K) : Prop :=
  ∃ a d : K, ∀ S, Table (P^3) (weight a d*Q) S 54 67 1 → entry S 5 53 = 0

theorem split (h : Data 2 7 3 2 9 1 P Q R f J) (hz : f.rootMultiplicity 0 = 4)
    (h₀ : (faceCol (dir 1 1) 18 P).rootMultiplicity 0 = 12) : Test P Q := by
  have ho := (h.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by omega) (by omega)).2
  obtain ⟨a,ha,h₁,_⟩ := ho.one_orbit (p := 1) (by decide) (by decide : 0 < 12) rfl h.table.first h₀
  simp only [Nat.cast_one] at h₁
  have hP := ho.cap_large rfl h.table.first h₀ h.equation h.jn rfl
  have h' := h.shear (l := 1) (by decide) le_rfl a
  have ho' := (h'.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by omega) (by omega)).2
  have hQ := ho'.cap_small rfl h'.table.first (by
    rw [OuterOrders.diagonal_shift h.table.first a (by rw [zero_add,h₁]; decide),zero_add,h₁])
  have hs := (h.table.source h.source (by decide) (E' := 12) (F' := 42) rfl rfl).single.denominator
    (by decide : 0 < 3)
  have hp : Bound (inward 1 1) (center 0 (invert 1 18 P)^3) (-36) := by
    simp only [center,map_zero,add_zero,subst_id]
    exact (capped_inward hP (p := 1) h.table.first (D := 12) rfl).pow 3
  have hv : Bound (inward 1 1) (center a (invert 1 18 P)^3) (-18) := by
    have hg := capped_inward hQ (p := 1) h'.table.first (D := 6) rfl
    rw [reindex_shear (by decide)] at hg
    exact hg.pow 3
  have hd : (border (invert 1 18 P)).natDegree = 18 :=
    (h.table.monic.invert h.table.first).border_degree
  have ht : border (invert 1 18 P) = faceCol (dir 1 1) 18 P :=
    h.table.first.border_reindex 1
  have hn : border (invert 1 18 P) ≠ 0 := (h.table.monic.invert h.table.first).border_ne
  obtain ⟨d,hd'⟩ := cancel_split hs (by rw [map_pow,natDegree_pow,hd]) ha
    (by rw [map_pow,order_pow hn,ht,h₀])
    (by change (faceCol (dir 1 1) 18 P).rootMultiplicity a = 6 at h₁
        rw [map_pow,order_pow hn,ht,h₁])
    (by rw [map_pow]; exact hp) (by rw [map_pow]; exact hv)
  refine ⟨a,d,?_⟩
  intro S s
  rw [← s.reverse_entry (u := 9) rfl]
  apply hd'
  have hS := s.reverse 100
  have hG : Bound (dir 1 1) (weight a d) 4 := weight_level a d
  have hI : invert 1 67 (weight a d * Q) = backward a d * invert 1 63 Q := by
    rw [← reverse_weight]
    exact hG.reindex_mul h.table.second 1
  have hII : invert 1 54 (P^3) = invert 1 18 P ^ 3 := h.table.first.reindex_pow 1 3
  rwa [hI,hII] at hS

end J2.TwoThirtyOne
