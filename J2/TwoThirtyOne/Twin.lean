module

public import J2.TwoThirtyOne.Single
public import J2.Poles.Rescale

/-! # The two fourth-order roots at (66,231) -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K}

structure Twin (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Data 2 7 3 2 9 4 P Q R f J where
  leftRoot : f.rootMultiplicity 0 = 4
  rightRoot : f.rootMultiplicity 1 = 4
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1

namespace Twin

private theorem masses (h : Branch P Q H z 33 2 7 24 9 3 1 3 2 4) :
    (GD.unitLeading (col H)).rootMultiplicity (z^3) = 4 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 4 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 24 9 3 1 3 2 4).corners 2 7).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 4)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 3 h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

private theorem normalize (d : Poles.Data 2 7 3 2 9 4 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 4)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 4) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Twin U V W F j := by
  by_cases hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact (second_single d h₀ hl).elim
  push Not at hl
  obtain ⟨b,hb,hm⟩ := hl
  have h₁ := (hs b).resolve_left (by omega)
  obtain ⟨U,V,W,j,e⟩ := d.rescale hb (by decide) (by decide)
  refine ⟨_,_,_,_,_,e,by rw [scaled_order_at hb d.monic.ne_zero,mul_zero,h₀],
    by rw [scaled_order_at hb d.monic.ne_zero,mul_one,h₁],?_⟩
  intro t ht hu
  rw [scaled_order_at hb d.monic.ne_zero]
  have hh := three_orders d.monic.ne_zero (mul_ne_zero hb ht)
    (show b*t ≠ b by simpa [hb] using hu) hb.symm
  have hd := d.degree
  omega

theorem input (h : Branch P Q H z 33 2 7 24 9 3 1 3 2 4) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Twin U V W F j := by
  obtain ⟨hz,hl⟩ := masses h
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  apply normalize (g.translate (z^3))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _

end Twin

end J2.TwoThirtyOne
