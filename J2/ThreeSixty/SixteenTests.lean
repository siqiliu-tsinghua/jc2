module

public import J2.ThreeSixty.FifthSignal
public import J2.FiveSimple.Exclude
public import J2.Residue.Select

/-! # Isolation and descent of the two moments on the six-fifths slope -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open Cluster Sixteen
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]} {L : K[X]} {u : K}
    {U V G W : Plane K} {i : ℕ}

namespace SixteenTests

theorem localize (h : Face 2 3 20 4 20 P Q f J)
    (hz : f.rootMultiplicity z = 16) (hl : ∀ a, a ≠ z → f.rootMultiplicity a ≤ 4)
    (hw : Piece P (G*Q) U W 40 512) (hi : i ≤ 22) :
    Value (center z P) (center z (G*Q)) 32 512 i (entry W i 39) := by
  have hb := hw.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  refine hw.select_power (by rw [hb,order_pow h.monic.ne_zero,hz])
    (by decide) (by decide) (by omega) (h.source.multiple _) ?_
  intro a ha _
  rw [hb,order_pow h.monic.ne_zero]
  have := hl _ ha
  constructor
  · omega
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (↑(2*20:ℕ) : ℤ)+i-↑(3*20:ℕ) ≤ 2 by omega)
    (by omega)) (by omega)

theorem delay (h : Face 2 3 20 4 20 P Q f J)
    (hz : f.rootMultiplicity z = 16) (hl : ∀ a, a ≠ z → f.rootMultiplicity a ≤ 4)
    (t : OnSlope (subst (x K) (shiftY 1 u) (center z P))
      (subst (x K) (shiftY 1 u) (center z Q)) H 5 4 14)
    (hw : Piece P (G*Q) U W 40 512) : X^21 ∣ slice W 39 := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [slice_coeff]
  have hv := (localize h hz hl hw (i := i) (by omega)).shift (by decide) (by decide : 0 < 1) u
  by_contra hn
  have hh := hv.zoom_min hn (by decide) t.tie.ap t.tie.bp t.tie.first
    (n := 288) (by
      rw [map_mul,map_mul,map_mul]
      refine dvd_mul_of_dvd_right ?_ _
      exact ⟨_,zoom_eq (m := 288) (by norm_num; simpa using t.tie.second)⟩)
    (by decide)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem weighted (t : OnSlope P Q H 5 4 14) (hv : Value P (y K*Q) 32 512 22 0) :
    AtIndex (focus 6 5 32 P) (y K*focus 6 5 48 Q) 32 256 2 0 := by
  have he : zoom 6 5 Q = x K^288*focus 6 5 48 Q := zoom_eq (m := 288) (by
    norm_num
    simpa using t.tie.second)
  refine hv.zoom_to (by decide) t.tie.ap t.tie.bp t.tie.first (n := 294) ?_ rfl (by decide)
  rw [map_mul,he,show zoom 6 5 (y K) = x K^6*y K from subst_y _ _,mul_mul_mul_comm,← pow_add]

theorem finish (w : Chart P Q 2 3 20 4 16) (t : OnSlope P Q H 5 4 14)
    (ho : Orbits (GD.unitLeading (col H)) L 5 1) (hl : fifthOrders (Opposite.masses L))
    (hv : Value P Q 32 512 21 0) (hw : Value P (y K*Q) 32 512 22 0) : False := by
  obtain ⟨α,β,J',ha,_,s⟩ := normalized_child w t.tie t.cut t.split
  have hp := (t.tie.first.focus_character_of_dvd (u := 4) (E := 3)
    (by decide) (by decide) (by decide)).scale α
  have hq := (t.tie.second.focus_character_of_dvd (u := 4) (E := 2)
    (by decide) (by decide) (by decide)).scale β
  rcases hl with hl|hl
  · have ht := hv.next (by decide) t.tie.ap t.tie.bp t.tie.first t.tie.second
      (j := 3) (M := 256) rfl (by decide)
    obtain ⟨g,hg,_⟩ := FiveMixed.balance s ho hp hq (ht.scale_zero ha β)
    obtain ⟨S,hs⟩ := s.clock
    exact FiveSimple.impossible hs ho s.monic hl hg
  refine fifthSignal s ho hl hp hq ?_
  rw [mul_left_comm]
  exact (weighted t hw).scale_zero ha β

end SixteenTests

end J2.ThreeSixty
