module

public import J2.RatioMoment.Heavy
public import J2.RatioMoment.Affine
public import J2.TwoQuintics.End
public import J2.Path.Apply

/-! # Two fivefold roots and a light horizontal companion -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles MomentOrder RatioMoment TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

variable {f : K[X]} {J : K}

open scoped Classical

private theorem five (h : Heavy 3 7 3 2 12 5 1 2 1 P Q f J z) : False := by
  have h₀ := h.toFace.translate z
  have ho (t : K) : (f.comp (X+C z)).rootMultiplicity t = f.rootMultiplicity (t+z) := by
    rw [order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have hz : (f.comp (X+C z)).rootMultiplicity 0 = 5 := by rw [ho,zero_add,h.root]
  by_cases hc : (group f 5).card ≤ 1
  · have hv := h.quiet (i := 4) (N := 200)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 4 7) rfl hc (by decide) (by decide) (by decide)
      (by decide +kernel)
    apply TwoThirtyOne.fifth_test h₀ hz
    simpa only [pow_one] using h.value hv (by decide) (by decide) 1
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hc)
  obtain ⟨b,hb,hm⟩ : ∃ b : K, b ≠ 0 ∧ (f.comp (X+C z)).rootMultiplicity b = 5 := by
    by_cases ha : x = z
    · refine ⟨y-z,sub_ne_zero.mpr (ha ▸ hne.symm),?_⟩
      rw [ho,sub_add_cancel]; exact (mem_group (by decide)).mp hy
    refine ⟨x-z,sub_ne_zero.mpr ha,?_⟩
    rw [ho,sub_add_cancel]; exact (mem_group (by decide)).mp hx
  obtain ⟨c,hh⟩ := h₀.rescale hb
  refine TwoQuintics.Twins.exclude ⟨hh,?_,?_,?_,?_⟩
  · rw [scaled_order_at hb h₀.monic.ne_zero,mul_zero,hz]
  · rw [scaled_order_at hb h₀.monic.ne_zero,mul_one,hm]
  · intro t
    rw [scaled_order_at hb h₀.monic.ne_zero,ho]
    exact h.masses _
  have hw (i : ℕ) (hi : i < 4) : Quiet (P^2) (Q^1) 200 i := by
    have ht : (group f 5).card ≤ 2 := by have := h.count; omega
    refine h.quiet (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 4 7) rfl ht (by omega) (by decide) (by omega) ?_
    interval_cases i <;> decide +kernel
  simpa only [pow_one] using h.window.affine (by decide : 4 < 200) hw
    (span_degree (K := K)).le (by decide) z hb (inv_ne_zero (pow_ne_zero (3*12) hb))
    (b^(7*12))⁻¹

theorem quintics (g : Routed P Q H z 3 7 36 12 33 12 3 1 3 2 5 ⟨33,3,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 2) (p := 1)
    (e := 6) (l := 1) (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  exact five h

end J2.ThreeThirtyNine
