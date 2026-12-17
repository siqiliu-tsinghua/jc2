module

public import J2.SevenPair.Transfer
public import J2.TwoForty.Seventh
public import J2.Poles.PrincipalScale
public import J2.Cover.Orbit
public import J2.Path.Crossing

/-! # The sevenfold column with either a constant or a degree-nine highest row -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem paired (h : Data 3 5 3 2 15 4 P Q R f J) (h₀ : f.rootMultiplicity 0 = 7)
    (h₁ : f.rootMultiplicity 1 = 7) : False := by
  have pair {U V T : Plane K} (g : Data 3 5 3 2 15 4 U V T f J) : Pair U V f J :=
    SevenPair.pair g.toFace h₀ h₁ g.table.monic.bound (g.table.second.axis_of_level (by decide))
  have hn : entry R 6 44 ≠ 0 := by
    intro hz
    exact Reduction.no_pair (pair h) (.inl ⟨_,h.table.poly,by rw [slice_coeff]; exact hz⟩)
  obtain ⟨U,V,T,g,hU,hV⟩ := h.bounds_of_residue (by decide) (by decide) (by decide)
    (p := 4) (by decide) rfl (z := 0) (by omega) (by omega) hn
  exact Reduction.no_pair (pair g) (.inr ⟨pair g,hU,hV⟩)

theorem paired_extra (h : Principal 3 5 3 2 15 7 9 P Q f W J)
    (hp : CornerBound (dir 1 4) P 9 45) (h₁ : f.rootMultiplicity 1 = 7) : False := by
  have pair {U V : Plane K} (g : Principal 3 5 3 2 15 7 9 U V f W J) : Pair U V f J :=
    SevenPair.pair ⟨by decide,by decide,by decide,by decide,g.bound,g.monic,g.deg,g.clock,g.first,g.second,
      g.jn,g.equation⟩ g.root h₁ g.poly.height g.secondHeight
  have hn : W.coeff 6 ≠ 0 := fun hz => Reduction.no_pair (pair h) (.inl ⟨_,h.poly,hz⟩)
  obtain ⟨U,V,g,hU⟩ := h.lower hn (by decide) (l := 4) hp
  have hV := g.right (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hU
  exact Reduction.no_pair (pair g) (.inr ⟨pair g,hU,hV⟩)

theorem orders (h : Branch P Q H z n 3 5 42 15 3 1 3 2 7) :
    (GD.unitLeading (col H)).rootMultiplicity (z^3) = 7 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 7 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 42 15 3 1 3 2 7).corners 3 5).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by decide +kernel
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

theorem full (h : Branch P Q H z 57 3 5 42 15 3 1 3 2 7) : False := by
  obtain ⟨hz,hl⟩ := orders h
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  have t := g.translate (z^3)
  have h₀ : ((GD.unitLeading (col H)).comp (X+C (z^3))).rootMultiplicity 0 = 7 := by
    rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  by_cases hs : ∀ b : K, b ≠ 0 →
      ((GD.unitLeading (col H)).comp (X+C (z^3))).rootMultiplicity b ≤ 1
  · exact t.seven_wide (p := 4) (by decide) (by decide) rfl h₀ hs
  push Not at hs
  obtain ⟨b,hb,hm⟩ := hs
  obtain ⟨_,_,_,_,d⟩ := t.rescale hb (by decide) (by decide)
  apply paired d
  · rw [scaled_order_at hb t.monic.ne_zero,mul_zero,h₀]
  rw [scaled_order_at hb t.monic.ne_zero,mul_one]
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_X,derivative_C]; simp)] at hm ⊢
  exact (hl _).resolve_left (by omega)

theorem extra (h : Branch P Q H z 60 3 5 42 15 3 1 3 2 7)
    (w : Normal P Q 3 5 45 15) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 9) rfl (.inl (by decide))
  by_cases hs : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact TwoForty.principal_seven g hp (by decide) hs
  push Not at hs
  obtain ⟨b,hb,hm⟩ := hs
  obtain ⟨_,_,d⟩ := g.rescale hb
  refine paired_extra d (hp.dilate _ _ _) ?_
  rw [scaled_order_at hb g.monic.ne_zero,mul_one]
  have hh := (orders h).2 (b+z^3)
  rw [GD.unit_order h.col_ne,← ho] at hh
  exact hh.resolve_left (by omega)

end J2.SevenPair
