module

public import J2.Path.Witness
import J2.Path.SingleOrbit
import J2.Seven345.Pair
import J2.Poles.Rescale
import J2.Cover.Full
import J2.OneFifty.Endgame

/-! # The 3 to 5 crossing of degree 345 -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f : K[X]} {J z : K}

private theorem at_zero (h : Data 3 5 3 2 18 4 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 7)
    (hl : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 7) : False := by
  by_cases hs : ∀ b : K, b ≠ 0 → f.rootMultiplicity b ≤ 1
  · exact h.seven_wide (p := 5) (by decide) (by decide) rfl h₀ hs
  push Not at hs
  obtain ⟨b,hb,hm⟩ := hs
  have h₁ := (hl b).resolve_left (by omega)
  obtain ⟨U,V,W,j,g⟩ := h.rescale hb (by decide) (by decide)
  refine Input.eliminate ⟨g,?_,?_,?_⟩
  · rw [scaled_order_at hb h.monic.ne_zero,mul_zero,h₀]
  · rw [scaled_order_at hb h.monic.ne_zero,mul_one,h₁]
  intro t ht hu
  rw [scaled_order_at hb h.monic.ne_zero]
  have hn : b*t ≠ b := by
    exact fun e => hu (mul_left_cancel₀ hb (e.trans (mul_one b).symm))
  have he := three_orders h.monic.ne_zero hb (Ne.symm hn) (Ne.symm (mul_ne_zero hb ht))
  rw [h.degree] at he
  exact (hl _).resolve_right (by omega)

theorem exclude (g : Routed P Q H z 3 5 51 18 51 18 3 1 3 2 7 ⟨51,3,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 51 18 3 1 3 2 7).corners 3 5).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  obtain ⟨_,_,_,_,d,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  let F := GD.unitLeading (col H)
  have ho' (t : K) : (F.comp (X+C (z^3))).rootMultiplicity t = F.rootMultiplicity (t+z^3) := by
    rw [order_comp d.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply at_zero (d.translate (z^3))
  · rw [ho',zero_add,hh.order (pow_ne_zero 3 h.root_ne),pow_one,hz]
  intro t
  rw [ho']
  by_cases he : t+z^3 = 0
  · rw [he]
    have hn := (Cover.positive_zero h).2
    left
    change (GD.unitLeading (col H)).rootMultiplicity 0 ≤ 1
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity (t+z^3) ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t+z^3,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

end J2.Seven345
