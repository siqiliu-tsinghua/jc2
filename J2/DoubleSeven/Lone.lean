module

public import J2.OneSixtyEight.Nonzero
public import J2.Poles.CappedMoment
public import J2.Poles.ResidueCap
public import J2.HundredEight.Slopes

/-! # A unique sevenfold point is impossible for every column of degree at least forty in step four -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}

structure Lone (B : ℕ) (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Poles.Data 2 3 4 3 B 5 P Q R f J where
  root : f.rootMultiplicity 0 = 7
  simple : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

namespace Lone
open Moment OneSixtyEight.Seven

variable (h : Lone B P Q R f J)
include h

theorem tie : Tie P Q 2 3 7 1 2 :=
  HundredEight.seven_chart (h.at_zero h.root (by decide))

theorem quiet : Quiet P (y K^7*Q) (2*B) 8 := by
  have := h.degree
  have := order_le_degree f 0
  have := h.root
  have he : (border P).rootMultiplicity 0 = 14 := by
    rw [h.first,order_pow h.monic.ne_zero,h.root]
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul h.tie.second).mono (by decide)
  apply Moment.quiet (r := 28) h.table.monic (by omega) he (by decide : 0 < 1)
    (by decide : 0 < 2) h.tie.first h₁ (h.source.multiple _)
  · intro i hi t hne hv
    rw [h.first,order_pow h.monic.ne_zero] at hv ⊢
    have := h.simple t hne
    rw [show f.rootMultiplicity t = 1 by omega]
    omega
  intro i hi
  omega

theorem quotient : ∃ Z, OneSixtyEight.Seven.Quotient P Q Z (B+7) ∧
    entry Z 4 6 = entry R 4 (2*B-1) := by
  have := h.degree
  have := order_le_degree f 0
  have := h.root
  have ha := h.quiet
  have hq : Bound (axis 1) Q (3*B) := h.table.second.axis_of_level (by decide)
  obtain ⟨Z,hy,hx,hz⟩ := ha.clear h.table.monic (by omega)
    ((bound_y_pow _ _).mul hq)
  have hn : (border P).coeff 14 ≠ 0 := by
    rw [← show (border P).rootMultiplicity 0 = 14 by
      rw [h.first,order_pow h.monic.ne_zero,h.root],row_order_zero]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr h.table.monic.border_ne
  have h₁ : Bound (inward 1 2) (y K^7*Q) (-28) :=
    (((bound_y _ _).pow _).mul h.tie.second).mono (by decide)
  have hw := Moment.bound h.tie.first h₁ (by rw [wt_inward,idx_left,idx_right]; decide) hn hx hz
  obtain ⟨L,_,he⟩ := h.table.div
  exact ⟨Z,⟨⟨hx,hy.mono (by omega)⟩,hw,hz⟩,Moment.compare (k := 6) h.table.monic (by omega)
    ha hz h.table.low he (by decide)⟩

theorem data (hz : OneSixtyEight.Seven.Quotient P Q Z (B+7)) :
    entry Z 4 6 ≠ 0 ∧ entry Z 5 4 ≠ 0 := by
  obtain ⟨u,σ,_,t,hs⟩ := realize_of h.monic h.root h.first h.second h.tie h.equation h.jn hz
  exact ⟨fun he => hs.fourth (by rw [t.z.read 4 6 rfl,he,mul_zero]),
    fun he => hs.fifth (by rw [t.z.read 5 4 rfl,he,mul_zero])⟩

theorem pole : entry R 4 (2*B-1) ≠ 0 := by
  obtain ⟨Z,hZ,he⟩ := h.quotient
  exact he.symm.trans_ne (h.data hZ).1

theorem regular (hb : B = m*4+4) (hm : 4 ≤ m) (cap : Bound (axis 0) P 8) : False := by
  have hz := h.root
  have hB : 20 ≤ B := by omega
  have ho := (h.outer_orders (z := 0) (by decide) (by decide) (by omega)
    (by omega) (by omega)).2
  obtain ⟨S,hs⟩ := table h.table.monic (by omega) (by decide : 0 < 5) h.table.first
    (n := 2+3*B) (Q := y K^2*Q) (by
      rw [Nat.cast_add,add_mul]
      exact ((bound_y K _).pow 2).mul h.table.second)
  have he := ho.capped_moment cap (t := m+1) (by omega) h.table h.source
    (by decide) (G := 2*B*5-8) (by omega) (H := 3*B*5-12) (by omega) (by decide) (by decide) (by omega)
    hs (by omega) (i := 5) (by decide)
  obtain ⟨Z,hZ,_⟩ := h.quotient
  obtain ⟨L,_,hl⟩ := hs.div
  apply (h.data hZ).2
  have hh : y K^(4+1)*(y K^2*Q) = y K^7*Q := by rw [← mul_assoc,← pow_add]
  rw [Moment.compare (k := 4) (N := 8) h.table.monic (by omega)
    (by rw [hh]; exact h.quiet) (by rw [hh]; exact hZ.relation) hs.low hl (by decide)]
  exact he

theorem impossible (hb : B = m*4+4) (hm : 4 ≤ m) : False := by
  have ho := h.root
  obtain ⟨U,V,W,g,hp,_⟩ := h.bounds_of_residue (z := 0) (by decide) (by decide)
    (by decide) hm hb (by omega) (by omega) h.pole
  exact (Lone.regular ⟨g,h.root,h.simple⟩ hb hm hp)

end Lone

end J2.DoubleSeven
