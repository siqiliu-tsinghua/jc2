module

public import J2.Seventeen.Finite
public import J2.Poles.SharpBox
public import J2.Path.Apply
public import J2.Path.SingleOrbit
public import J2.Residue.AtFace
public import J2.Transfer.Branch

/-! # The pole at the marked seventeen and the remaining horizontal masses -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
    {z : K} {A : Polynomial K}

structure Seventeens (P Q : Plane K) (f : K[X]) (J : K) : Prop
    extends Seventeen.Marked 21 P Q f J where
  hp : Moment.Box P 12 42
  hq : Moment.Box Q 18 63
  full : (slice P 42).natDegree = 12
  step : ∀ t : K, t ≠ 0 → 6 ∣ (slice P 42).rootMultiplicity t

private theorem at_mark (g : Branch P Q H z 84 2 3 57 21 3 1 6 2 17)
    {U V : Plane K} {J : K} (h : Face 2 3 6 2 21 U V (GD.unitLeading (col H)) J) :
    Seventeen.Marked 21 (center (z^3) U) (center (z^3) V)
      ((GD.unitLeading (col H)).comp (X+C (z^3))) J := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 3) (by decide) (by decide +kernel)
  refine ⟨h.translate _,?_,?_,by decide⟩
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  obtain ⟨S,hS⟩ := h.clock
  have := hS.no_resonance (t+z^3)
  have := hl (t+z^3) (by simpa)
  omega

theorem seventeen_order (g : Branch P Q H z 84 2 3 57 21 3 1 6 2 17)
    (hp : Top (axis 1) P 42) (hr : Fraction P Q 42 A R) (hd : A*slice P 42 ≠ 0) :
    slice R 41 ≠ 0 ∧ (A*slice P 42).rootMultiplicity 0 ≤ (slice R 41).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,W,J,h,hw,ht,hx⟩ :=
    g.face_piece hp (by decide) (e := 9) rfl (N := 100) (by decide) hr
  have hs (i : ℕ) (hi : i ≤ 6) : (slice W 41).coeff i = 0 ↔ i < 6 := by
    rw [slice_coeff,← shift_entry hw.low (by decide) (z^3)]
    exact (at_mark g h).initial (hw.shift _) (by rw [border_center,border_center,ht]) hi
  have h₁ : X^6 ∣ slice W 41 := X_pow_dvd_iff.mpr fun i hi => (hs i hi.le).mpr hi
  have h₂ : (slice W 41).coeff 6 ≠ 0 := mt (hs 6 le_rfl).mp (lt_irrefl _)
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 6 < 100) h₁ h₂
  exact ⟨h₃,by norm_num at h₄; omega⟩

theorem seventeen_input (g : Routed P Q H z 2 3 63 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Seventeens U V f J := by
  obtain ⟨U,V,J,h,hp,hq,hd,ho⟩ := g.toBranch.sharp_box g.centered (by decide) rfl
    (seventeen_order g.toBranch)
  refine ⟨_,_,_,_,at_mark g.toBranch h,hp.centered _,hq.centered _,?_,?_⟩
  · rw [shift_slice hp.right]; exact hd
  intro t ht
  rw [shift_slice hp.right,ho t ht]
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,_,ha,_,he,_⟩ := hT.powers
  rw [hT.top_orders.2.2 t]
  exact g.toBranch.step_root (hT.minimal.horizontal hT.left) ha he hT.ne t

end J2.TwoFiftyTwo
