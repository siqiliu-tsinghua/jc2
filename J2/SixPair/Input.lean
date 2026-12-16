module

public import J2.SixPair.Frame
public import J2.Poles.Rescale
public import J2.Cover.Orbit
public import J2.Path.Crossing
public import J2.OneFifty.Endgame

/-! # The possible root distributions over the last branch of degree 315 -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q H T R U V W : Plane K} {f M : K[X]}
  {J a b z u v w : K} {γ i d k : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem masses {n : ℕ} (h : Branch P Q H z n 2 3 91 14 7 1 7 6 6) :
    (GD.unitLeading (col H)).rootMultiplicity (z^7) = 6 ∧
    ∀ t : K, (GD.unitLeading (col H)).rootMultiplicity t ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity t = 6 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 91 14 7 1 7 6 6).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 6)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 7 h.root_ne),pow_one,hz],?_⟩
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

omit [CharZero K] [IsAlgClosed K] in
theorem simple_rest {b : K} (hf : f ≠ 0) (hd : f.natDegree = 14)
    (h₀ : f.rootMultiplicity 0 = 6) (hb : b ≠ 0) (h₁ : f.rootMultiplicity b = 6)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 6) :
    ∀ t : K, t ≠ 0 → t ≠ 1 → (scaled b 14 f).rootMultiplicity t ≤ 1 := by
  intro t ht hu
  rw [scaled_order_at hb hf]
  have := three_orders hf (Ne.symm hb) (Ne.symm (mul_ne_zero hb ht))
    (show b ≠ b*t by simpa [eq_comm,hb] using hu)
  have := hs (b*t)
  omega

omit [CharZero K] [IsAlgClosed K] in
private theorem normalize (d : Poles.Data 2 3 7 6 14 8 P Q R f J)
    (h₀ : f.rootMultiplicity 0 = 6)
    (hs : ∀ t : K, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 6) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Frame 8 U V W F j := by
  by_cases hl : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact ⟨_,_,_,_,_,d,h₀,hs 1,fun t ht _ => hl t ht⟩
  push Not at hl
  obtain ⟨b,hb,hm⟩ := hl
  have h₁ := (hs b).resolve_left (by omega)
  obtain ⟨U,V,W,j,e⟩ := d.rescale hb (by decide) (by decide)
  refine ⟨_,_,_,_,_,e,by rw [scaled_order_at hb d.monic.ne_zero,mul_zero,h₀],
    Or.inr (by rw [scaled_order_at hb d.monic.ne_zero,mul_one,h₁]),?_⟩
  exact simple_rest d.monic.ne_zero d.degree h₀ hb h₁ hs

theorem input (h : Branch P Q H z 105 2 3 91 14 7 1 7 6 6) :
    ∃ U V W : Plane K, ∃ F : Polynomial K, ∃ j : K, Frame 8 U V W F j := by
  obtain ⟨hz,hl⟩ := masses h
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 8) rfl rfl
  apply normalize (g.translate (z^7))
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  exact hl _

end J2.SixPair
