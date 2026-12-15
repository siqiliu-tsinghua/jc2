module

public import J2.EightCycles.Stage
public import J2.Residue.Ceiling
public import J2.Residue.Select
public import J2.Residue.AtFace
public import J2.Path.Apply

/-! # The pole of order two excludes the twenty-fourfold branch in degree 297 -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T R : Plane K}
    {f : K[X]} {J z : K}

theorem order (h : Face 2 3 9 2 27 P Q f J) (hz : f.rootMultiplicity z = 24)
    (hw : Piece P Q T R 54 96) (hb : border T = border P) :
    X^10 ∣ slice R 53 ∧ (slice R 53).coeff 10 ≠ 0 := by
  have ho (w : K) : (border T).rootMultiplicity w = 2*f.rootMultiplicity w := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have he (i : ℕ) (hi : i ≤ 10) : (slice R 53).coeff i = 0 ↔ i < 10 := by
    rw [slice_coeff]
    apply critical (h.chart hz (by decide)) _ hi
    refine hw.select (z := z) (k := 48) (by rw [ho,hz]) (by decide) (by decide)
      (by omega) h.source ?_
    intro w hn _
    have hl := Cover.two_orders h.monic.ne_zero hn
    rw [hz,h.degree] at hl
    rw [ho]
    have ht := mul_le_mul_of_nonneg_right (show (↑(2*9:ℕ)+i-↑(3*9:ℕ):ℤ) ≤ 1 by omega)
      (Int.natCast_nonneg (2*f.rootMultiplicity w))
    norm_num at ht ⊢
    omega
  exact ⟨X_pow_dvd_iff.mpr fun i hi => (he i hi.le).mpr hi,
    fun hh => lt_irrefl _ ((he 10 le_rfl).mp hh)⟩

theorem second (g : Routed P Q H z 2 3 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hp : Top (axis 1) P (↑(2*27:ℕ)) := h.minimal.horizontal h.left
  have hq : Top (axis 1) Q (↑(3*27:ℕ)) := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) hq.bound
  have hn := h.top_orders.1
  have ha := pow_ne_zero n hn
  obtain ⟨U,V,B,W,J,hf,hw,hb,hx⟩ := g.toBranch.face_piece hp (by decide)
    (e := 12) rfl (N := 96) (by decide) hr
  have hz := (GD.unit_order g.toBranch.col_ne _).trans g.toBranch.col_order
  obtain ⟨h₁,h₂⟩ := order hf hz hw hb
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) (mul_ne_zero ha hn)
    (by decide : 10 < 96) h₁ h₂
  apply h.single_strict (h.only_center g.centered (by decide)) hr ha h₃
    (k := 2) _ (by decide) (by decide)
  norm_num at h₄
  omega

end J2.EightCycles
