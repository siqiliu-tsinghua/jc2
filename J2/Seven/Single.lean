module

public import J2.Seven.Entry
public import J2.Residue.AtFace
public import J2.Residue.Select
public import J2.Path.SingleOrbit
public import J2.Residue.Single

/-! # Fourth-order residue at a unique sevenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Seven
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
  {g A M B : ℕ} {z : K} {L : Polynomial K}

theorem four (h : Branch P Q H z g 2 3 M B 4 1 4 3 7) (hb : 7 < B)
    (ht : (GD.unitLeading (col H)).rootMultiplicity (z^4) = 7)
    (hl : ∀ t : K, t ≠ z^4 → (GD.unitLeading (col H)).rootMultiplicity t ≤ 1)
    (hp : Top (axis 1) P (↑(2*B:ℕ))) (hr : Fraction P Q (2*B) L R)
    (hd : L*slice P (2*B) ≠ 0) :
    slice R (2*B-1) ≠ 0 ∧ (L*slice P (2*B)).rootMultiplicity 0 ≤
      (slice R (2*B-1)).rootMultiplicity 0+4 := by
  obtain ⟨U,V,T,W,J,hf,hw,hT,hx⟩ :=
    h.face_piece hp (by omega) (by decide : 3*4+4 = 2*4+8) (by decide : 0 < 32) hr
  have hc := hf.chart ht (by decide)
  have hz : (border T).rootMultiplicity (z^4) = 14 := by
    rw [hT,hf.first,order_pow hf.monic.ne_zero,ht]
  have hv (i : ℕ) (hi : i ≤ 4) :
      Value (center (z^4) U) (center (z^4) V) 14 32 i (entry W i (2*B-1)) := by
    refine hw.select hz (by decide) (by omega) (by omega) hf.source ?_
    intro t ht _
    have := hl t ht
    rw [hT,hf.first,order_pow hf.monic.ne_zero]
    refine ⟨by omega,?_⟩
    apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _))
    decide
  have h₁ : X^4 ∣ slice W (2*B-1) := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    rw [slice_coeff]
    have t := HundredEight.seven_chart hc
    exact (hv i hi.le).early (by decide) t.ap t.bp t.first t.second (by omega) (by decide)
  have h₂ : (slice W (2*B-1)).coeff 4 ≠ 0 := by
    rw [slice_coeff]
    intro he
    have hh := hv 4 le_rfl
    rw [he] at hh
    exact no_vanish_chart hc hh
  obtain ⟨hn,ho⟩ := hx.ramified_order (by decide) hd (by decide : 4 < 32) h₁ h₂
  exact ⟨hn,by omega⟩

theorem exclude_single {T : Plane K} (h : Branch P Q H z g 2 3 M B 4 1 4 3 7)
    (hb : 7 < B) (hc : ((Sieve.Edge.mk M B 4 1 4 3 7).corners 2 3).all (fun t =>
      decide (t.2.sum < 7+7) && t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true)
    (hh : Horizontal P Q T 2 3 A B) (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ B)
    (ha : 5*B ≤ A) : False := by
  obtain ⟨ht,hl⟩ := h.single_orbit (l := 1) (by decide) hc
  have hp := h.minimal.horizontal hh.left
  have hq := h.minimal.horizontal_right hh.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by omega) hq.bound
  have hx := hh.top_orders.1
  have hn := pow_ne_zero n hx
  obtain ⟨hn',ho⟩ := four h hb ht hl hp hr (mul_ne_zero hn hx)
  have hu := hh.single_pole hs hr hn hn' ho
  have hv := hh.infinity hr hn hn' (by decide : 0 < 5) ha
  omega

end J2.Seven
