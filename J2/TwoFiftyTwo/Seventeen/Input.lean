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
    {z : K} {A : Polynomial K} {m d n M : ℕ}

structure Seventeens (P Q : Plane K) (f : K[X]) (J : K) (m : ℕ := 21) : Prop
    extends Seventeen.Marked m P Q f J where
  size : 18 < m
  double : ∃ t : K, t ≠ 0 ∧ f.rootMultiplicity t = 2
  hp : Moment.Box P 12 (2*m)
  hq : Moment.Box Q 18 (3*m)
  full : (slice P (2*m)).natDegree = 12
  step : ∀ t : K, t ≠ 0 → 6 ∣ (slice P (2*m)).rootMultiplicity t

def seventeenCorners (M m : ℕ) : Prop :=
  ((Sieve.Edge.mk M m 3 1 6 2 17).corners 2 3).all (fun t =>
    decide (t.2.sum < 17+17) && t.2.all fun i => decide (i ≤ 3 ∨ i = 17)) = true

theorem seventeen_mark (g : Branch P Q H z d 2 3 M m 3 1 6 2 17)
    (hm : 18 < m) (hc : seventeenCorners M m)
    {U V : Plane K} {J : K} (h : Face 2 3 6 2 m U V (GD.unitLeading (col H)) J) :
    Seventeen.Marked m (center (z^3) U) (center (z^3) V)
      ((GD.unitLeading (col H)).comp (X+C (z^3))) J := by
  obtain ⟨hz,hl⟩ := g.single_orbit (l := 3) (by decide) hc
  refine ⟨h.translate _,?_,?_,by omega⟩
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C]
  obtain ⟨S,hS⟩ := h.clock
  have := hS.no_resonance (t+z^3)
  have := hl (t+z^3) (by simpa)
  omega

theorem marked_order (g : Branch P Q H z d 2 3 M m 3 1 6 2 17)
    (hm : 18 < m) (hc : seventeenCorners M m)
    (hp : Top (axis 1) P (↑(2*m:ℕ))) (hr : Fraction P Q (2*m) A R) (hd : A*slice P (2*m) ≠ 0) :
    slice R (2*m-1) ≠ 0 ∧ (A*slice P (2*m)).rootMultiplicity 0 ≤ (slice R (2*m-1)).rootMultiplicity 0+3 := by
  obtain ⟨U,V,T,W,J,h,hw,ht,hx⟩ :=
    g.face_piece hp (by omega) (e := 9) rfl (N := 100) (by decide) hr
  have hs (i : ℕ) (hi : i ≤ 6) : (slice W (2*m-1)).coeff i = 0 ↔ i < 6 := by
    rw [slice_coeff,← shift_entry hw.low (by omega) (z^3)]
    exact (seventeen_mark g hm hc h).initial (hw.shift _) (by rw [border_center,border_center,ht]) hi
  have h₁ : X^6 ∣ slice W (2*m-1) := X_pow_dvd_iff.mpr fun i hi => (hs i hi.le).mpr hi
  have h₂ : (slice W (2*m-1)).coeff 6 ≠ 0 := mt (hs 6 le_rfl).mp (lt_irrefl _)
  obtain ⟨h₃,h₄⟩ := hx.ramified_order (by decide) hd (by decide : 6 < 100) h₁ h₂
  exact ⟨h₃,by norm_num at h₄; omega⟩

theorem marked_input (g : Routed P Q H z 2 3 n m M m 3 1 6 2 17 ⟨M,3,[]⟩)
    (hm : 18 < m) (hc : seventeenCorners M m) (hu : 3*m = n) (hk : n ≤ M+m) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Seventeens U V f J m := by
  obtain ⟨U,V,J,h,hp,hq,hd,ho⟩ := g.toBranch.sharp_box g.centered hk hu
    (marked_order g.toBranch hm hc)
  refine ⟨_,_,_,_,seventeen_mark g.toBranch hm hc h,hm,?_,hp.centered _,hq.centered _,?_,?_⟩
  · refine ⟨-(z^3),neg_ne_zero.mpr (pow_ne_zero 3 g.root_ne),?_⟩
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,neg_add_cancel]
    obtain ⟨S,hS⟩ := h.clock
    have he := hS.no_resonance 0
    have hf := g.col_zero
    rw [GD.unit_order g.col_ne] at he ⊢
    omega
  · rw [shift_slice hp.right]; exact hd
  intro t ht
  rw [shift_slice hp.right,ho t ht]
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨a,_,ha,_,he,_⟩ := hT.powers
  rw [hT.top_orders.2.2 t]
  exact g.toBranch.step_root (hT.minimal.horizontal hT.left) ha he hT.ne t

theorem seventeen_input (g : Routed P Q H z 2 3 63 21 57 21 3 1 6 2 17 ⟨57,3,[]⟩) :
    ∃ (U V : Plane K) (f : K[X]) (J : K), Seventeens U V f J :=
  marked_input g (by decide) (by unfold seventeenCorners; decide +kernel) rfl (by decide)

end J2.TwoFiftyTwo
