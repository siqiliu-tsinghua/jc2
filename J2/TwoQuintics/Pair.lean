module

public import J2.PowerTrace.Pair
public import J2.PowerTrace.Budget
public import J2.TwoTwentyEight.PairFactor
public import J2.Poles.Rescale

/-! # The first unseparated moment of two fivefold roots -/

@[expose] public section
noncomputable section
namespace J2.TwoQuintics
open Polynomial Residue Poles MomentOrder TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f M : K[X]} {z J v : K}

open scoped Classical

structure Twins (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    FullClass 3 7 3 2 12 4 5 1 P Q R f J where
  secondRoot : f.rootMultiplicity 1 = 5

omit [CharZero K] in
theorem normalize (h : FullClass 3 7 3 2 12 4 5 1 P Q R f J)
    (hc : 1 < (group f 5).card) :
    ∃ U V W : Plane K, ∃ g L, Twins U V W g L := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
  obtain ⟨b,hb,hm⟩ : ∃ b : K, b ≠ 0 ∧ f.rootMultiplicity b = 5 := by
    by_cases ha : x = 0
    · exact ⟨y,by rw [ha] at hne; exact hne.symm,(mem_group (by decide)).mp hy⟩
    exact ⟨x,ha,(mem_group (by decide)).mp hx⟩
  obtain ⟨U,V,W,j,e⟩ := h.toData.rescale hb (by decide) (by decide)
  have h₀ := h.root
  have h₁ : (scaled b 12 f).rootMultiplicity 0 = 5 := by
    rw [scaled_order_at hb h.monic.ne_zero,mul_zero,h₀]
  have h₂ : (scaled b 12 f).rootMultiplicity 1 = 5 := by
    rw [scaled_order_at hb h.monic.ne_zero,mul_one,hm]
  refine ⟨U,V,W,_,j,⟨⟨e,?_,?_,?_⟩,h₂⟩⟩
  · exact h₁
  · intro t
    rw [scaled_order_at hb h.monic.ne_zero]
    exact h.masses _
  have := group_bound (scaled b 12 f) 5
  rw [e.degree] at this
  omega

omit [IsAlgClosed K] [CharZero K] in
theorem Twins.simple (h : Twins P Q R f J) (t : K) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    f.rootMultiplicity t ≤ 1 := by
  have hh := three_orders h.monic.ne_zero h₀ h₁ zero_ne_one
  rw [h.root,h.secondRoot,h.degree] at hh
  rcases h.masses t with ht|ht <;> omega

theorem Twins.test (h : Twins P Q R f J) :
    AtIndex (P^2) (vertical (span K)*Q) 72 200 4 0 := by
  have hw (i : ℕ) (hi : i < 4) : Quiet (P^2) (Q^1) 200 i := by
    have hc : (group f 5).card ≤ 2 := by have := h.count; omega
    refine h.toFullClass.ratio (by decide) (by decide) (by decide) (by decide) (by decide)
      (E := 135) rfl (F := 315) rfl (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 4 7) rfl hc (by omega) (by decide) (by omega) ?_
    interval_cases i <;> decide +kernel
  have ht := ratio_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 135) rfl (F' := 315) rfl (by decide) (by decide : 0 < 2)
    (by decide : 4 < 200) (span_degree (K := K)) span_monic (by decide) hw
  rwa [pow_one] at ht

theorem Twins.opposite (h : Twins P Q R f J) :
    ∃ v : K, Value (center 0 (P^2)) (center 0 (vertical (span K)*Q)) 30 200 4 v ∧
      Value (center 1 (P^2)) (center 1 (vertical (span K)*Q)) 30 200 4 (-v) := by
  obtain ⟨B,S,g,he⟩ := h.test
  have hb : border B = f^6 := by
    refine g.border_of_degree (by decide) (h.monic.pow _) (by rw [natDegree_pow,h.degree])
      one_ne_zero ?_
    rw [map_pow,h.first,← pow_mul,map_one,one_mul]
  exact g.rational_opposing (r := 6) (m := 12) hb h.monic h.degree h.root h.secondRoot
    zero_ne_one h.simple (by decide) (by decide) (by decide) (by decide : 4+2*18 < 200)
    ((h.source.multiple (vertical (span K))).denominator (by decide : 0 < 2))
    (by decide) (by decide) he

end J2.TwoQuintics
