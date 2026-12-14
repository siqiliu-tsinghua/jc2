module

public import J2.OneSixtyEight.Nonzero
public import J2.Poles.CappedMoment
public import J2.Poles.ResidueCap
public import J2.HundredEight.Slopes

/-! # A unique sevenfold pole in a column of degree 32 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {Z : Plane K}

structure Single (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop extends
    Poles.Data 2 3 4 3 16 5 P Q R f J where
  root : f.rootMultiplicity 0 = 7
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

namespace Single
open Moment OneSixtyEight.Seven

variable (h : Single P Q R f J)
include h

theorem tie : Tie P Q 2 3 7 1 2 :=
  HundredEight.seven_chart (h.at_zero h.root (by decide))

theorem quiet : Quiet P (y K^7*Q) 32 8 := by
  have he : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul h.tie.second).mono (by decide)
  apply Moment.quiet (r := 28) h.table.monic (by decide) he (by decide : 0 < 1)
    (by decide : 0 < 2) h.tie.first h₁ (h.source.multiple _)
  · intro i hi t hne hv
    rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
    have := h.simple t hne
    rw [show f.rootMultiplicity t = 1 by omega]
    omega
  intro i hi
  omega

theorem quotient : ∃ Z, OneSixtyEight.Seven.Quotient P Q Z 23 ∧
    entry Z 4 6 = entry R 4 31 := by
  have ha := h.quiet
  have hq : Bound (axis 1) Q 48 := h.table.second.axis_of_level (by decide)
  obtain ⟨Z,hy,hx,hz⟩ := ha.clear h.table.monic (by decide)
    ((bound_y_pow _ _).mul hq)
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← show (border P).rootMultiplicity 0 = 14 by
      rw [h.first,order_pow h.monic.ne_zero,h.root],row_order_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr h.table.monic.border_ne
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul h.tie.second).mono (by decide)
  have hw := Moment.bound h.tie.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hx hz
  obtain ⟨L,_,he⟩ := h.table.div
  exact ⟨Z,⟨⟨hx,hy⟩,hw,hz⟩,Moment.compare (k := 6) h.table.monic (by decide)
    ha hz h.table.low he (by decide)⟩

theorem data (hz : OneSixtyEight.Seven.Quotient P Q Z 23) :
    entry Z 4 6 ≠ 0 ∧ entry Z 5 4 ≠ 0 ∧
    entry Z 5 4*entry Z 7 0 ≠ entry Z 6 2*entry Z 6 2 := by
  obtain ⟨u,σ,_,t,hs⟩ := realize_of h.monic h.root h.first h.second h.tie h.equation h.jn hz
  refine ⟨fun he => hs.fourth (by rw [t.z.read 4 6 rfl,he,mul_zero]),
    fun he => hs.fifth (by rw [t.z.read 5 4 rfl,he,mul_zero]),?_⟩
  intro he
  apply hs.det
  rw [t.z.read 5 4 rfl,t.z.read 6 2 rfl,t.z.read 7 0 rfl]
  linear_combination u^2*he

theorem pole : entry R 4 31 ≠ 0 := by
  obtain ⟨Z,hZ,he⟩ := h.quotient
  exact he.symm.trans_ne (h.data hZ).1

theorem regular (cap : Bound (axis 0) P 8) : False := by
  have hz := h.root
  have ho := (h.outer_orders (z := 0) (by decide) (by decide) (by decide)
    (by omega) (by omega)).2
  obtain ⟨S,hs⟩ := table h.table.monic (by decide) (by decide : 0 < 5) h.table.first
    (n := 2+3*16) (Q := y K^2*Q) (by
      rw [Nat.cast_add,add_mul]
      exact ((bound_y K _).pow 2).mul h.table.second)
  have he := ho.capped_moment cap (t := 4) rfl h.table h.source
    (by decide) (G := 152) rfl (H := 228) rfl (by decide) (by decide) (by decide)
    hs (by decide) (i := 5) (by decide)
  obtain ⟨Z,hZ,_⟩ := h.quotient
  obtain ⟨L,_,hl⟩ := hs.div
  apply (h.data hZ).2.1
  have hh : y K^(4+1)*(y K^2*Q) = y K^7*Q := by rw [← mul_assoc,← pow_add]
  rw [Moment.compare (k := 4) (N := 8) h.table.monic (by decide)
    (by rw [hh]; exact h.quiet) (by rw [hh]; exact hZ.relation) hs.low hl (by decide)]
  exact he

end Single

end J2.TwoTwentyEight
