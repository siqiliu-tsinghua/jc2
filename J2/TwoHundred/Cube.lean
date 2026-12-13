module

public import J2.Approx.PowerZoom
public import J2.OneFifty.Endgame
public import J2.Poles.Three

/-! # Cubic approximations at a sixfold point splitting as 4+1+1 -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P U : Plane K} {f g : Polynomial K} {t w : K}
  {q : ℕ}

abbrev child (U : Plane K) := focus 3 2 (3*6) U

structure Fork (U : Plane K) : Prop where
  cube : ∃ g : Polynomial K, g.natDegree = 6 ∧ border (child U) = g^3
  center : ∃ V, PowerContact 3 (child U) 0 (3*4) 1 3 V
  satellites : ∃ (a b : K) (W Z : Plane K), a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
    PowerContact 3 (child U) a (3*1) 3 2 W ∧ PowerContact 3 (child U) b (3*1) 3 2 Z

variable [CharZero K] [IsAlgClosed K]

theorem Fork.size (h : Fork U) (hr : PowerRow 3 (child U) q f) :
    (q = 1 → 12 ≤ f.natDegree) ∧ (q = 2 → 10 ≤ f.natDegree) := by
  obtain ⟨V,hV⟩ := h.center
  obtain ⟨a,b,W,Z,ha,hb,hab,hW,hZ⟩ := h.satellites
  have hv := hV.order hr (by decide) (by decide) (by decide)
  have hw := hW.order hr (by decide) (by decide) (by decide)
  have hz := hZ.order hr (by decide) (by decide) (by decide)
  have hs := three_orders hr.nz ha.symm hb.symm hab
  omega

/-- Below order 15 both light centers supply four roots each. A deficit at
the heavy center would force a nonzero error on the first row of the fork. -/
theorem Fork.lift (h : Fork U) (hf : f.Monic) (hd : f.natDegree = 10)
    (hp : border P = f^3) (hl : Level (dir 1 1) P 30)
    (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (h₀ : f.rootMultiplicity 0 = 2) (h₁ : f.rootMultiplicity t = 2) (h₂ : f.rootMultiplicity w = 6)
    {A B : Plane K} (hA : PowerContact 3 P 0 (3*2) 5 1 A) (hB : PowerContact 3 P t (3*2) 5 1 B)
    (hU : PowerContact 3 P w (3*6) 3 2 U) :
    ∃ S, border S = f ∧ Level (dir 1 1) S 10 ∧ x K^15 ∣ P-S^3 := by
  apply Approx.lift (by decide) hf.ne_zero hd hp hl
  intro i L hi hR hd'
  have h₃ := hA.order hR (by decide) (by decide) (by decide)
  have h₄ := hB.order hR (by decide) (by decide) (by decide)
  have h₅ := hU.order hR (by decide) (by decide) (by decide)
  have ha : 4 ≤ L.rootMultiplicity 0 := by omega
  have hb : 4 ≤ L.rootMultiplicity t := by omega
  have hc : 12 ≤ L.rootMultiplicity w := by
    by_contra! hc
    have hs := three_orders hR.nz ht.symm hw.symm htw
    obtain ⟨g,hg,h₆⟩ := h.cube
    obtain ⟨u,M,hM,hm,hm'⟩ := hU.descend hR (by decide) (by decide) (by decide) (by omega) hg h₆
    have := h.size hM
    have := hM.pos
    omega
  rw [three_exact hf hd ht hw htw h₀ h₁ h₂,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  exact three_dvd hR.nz ht hw htw ha hb hc

theorem Fork.zoom (h : Fork U) (hp : Starts U (3*6)) (hb : Bound (inward 3 2) U (-54))
    {S : Plane K} (hs : x K^15 ∣ U-S^3) :
    ∃ T, x K^3 ∣ child U-T^3 := by
  obtain ⟨g,hg,h₆⟩ := h.cube
  apply Approx.focus_lift (a := 3) (b := 2) (by decide) (by decide) hp hb (by decide)
    (by decide) hg h₆ hs
  intro u L hL hd
  have := h.size hL
  have := hL.pos
  omega

end J2.TwoHundred
