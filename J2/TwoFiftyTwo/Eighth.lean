module

public import J2.TwoFiftyTwo.Triple.Values
public import J2.Poles.Rescale
public import J2.Residue.SingleSeries
public import J2.Path.OrbitRange
public import J2.Path.Apply
public import J2.OneFifty.Endgame

/-! # The 5 to 7 crossing at height eight -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] {P Q U W : Plane K}
    {f g M T : Polynomial K} {J z v a b : K}
    {H : Plane K} [IsAlgClosed K]

theorem Triple.normalized (h : Face 5 7 4 3 8 P Q f J) (hz : f.rootMultiplicity 0 = 3)
    (hs : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3)
    (hw : Piece P Q U W 40 200) (hb : border U = border P) : entry W 9 39 ≠ 0 := by
  by_cases hl : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 1
  · exact single h hz hl hw hb
  push Not at hl
  obtain ⟨t,ht,hu⟩ := hl
  have h₁ := (hs t).resolve_left (by omega)
  obtain ⟨j,hj⟩ := h.rescale ht
  have hv := hw.scale 1 ht (inv_ne_zero (pow_ne_zero 40 ht)) ((t^56)⁻¹)
  intro he
  apply both hj _ _ _ hv
  · rw [border_dilate,border_dilate,hb]
  · rw [entry_dilate,he,mul_zero]
  · rw [scaled_order_at ht h.monic.ne_zero,mul_zero,hz]
  · rw [scaled_order_at ht h.monic.ne_zero,mul_one,h₁]
  intro x hx hy
  rw [scaled_order_at ht h.monic.ne_zero]
  have hh := three_orders h.monic.ne_zero (mul_ne_zero ht hx)
    (show t*x ≠ t by simpa [ht] using hy) ht.symm
  have := hs (t*x)
  rw [hz,h₁,h.degree] at hh
  omega

theorem eighth (g : Routed P Q H z 5 7 28 8 28 8 4 1 4 3 3 ⟨28,4,[]⟩) : False := by
  obtain ⟨hz,hs⟩ := g.toBranch.orbit_range (l := 1) (by decide) (by decide +kernel)
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨L,V,B,R,j,h,hw,hb,he⟩ := single_series g.toBranch hT
    (hT.only_center g.centered (by decide)) (by decide) (N := 200) (by decide)
    (e := 12) rfl (w := 4) (by decide) (.inr ⟨by decide,by decide⟩)
  have hv := h.translate (z^4)
  have ho (x : K) : ((GD.unitLeading (col H)).comp (X+C (z^4))).rootMultiplicity x =
      (GD.unitLeading (col H)).rootMultiplicity (x+z^4) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  apply Triple.normalized hv (by rw [ho,zero_add,hz]) (fun t => by rw [ho]; apply hs)
    (hw.shift _) (by rw [border_center,border_center,hb])
  rw [shift_entry hw.low (by decide)]
  exact he 9 (by decide) (by decide)

end J2.TwoFiftyTwo
