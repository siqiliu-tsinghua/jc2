module

public import J2.RatioMoment.Heavy
public import J2.TwinTriples.End

/-! # Sixfold roots in two conjugate pairs with a nonmonic top coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

open MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

private theorem twoTriples (h : RatioMoment.Heavy 2 3 10 3 30 6 3 1 1 P Q f J z) : False := by
  have hw : RatioMoment.Control P Q 60 20 30 := by simpa using h.window
  have quiet (i : ℕ) (hi : i ≤ 13) : Quiet P Q 256 i := by
    refine hw.quiet (by omega) ?_
    intro j hj _
    have hc : (group f 6).card ≤ 4 := by have := h.count; omega
    refine sparse_heavy h.first h.monic.ne_zero (by decide) h.toFace.source.single hc h.masses
      (w := j-11) (by omega) (by omega) (by decide) (by omega) ?_
    intro t ht q v hq hv
    exact TwinTriples.delay (h.toFace.chart ht (by decide)) (by omega) (by omega) hv
  have ho : (border P).rootMultiplicity z = 12 := by rw [h.first,order_pow h.monic.ne_zero,h.root]
  have hh := RatioMoment.before (i := 13) (fun i hi => quiet i hi.le)
    hw.pos hw.monic hw.degree (by decide) (by decide) ho
  obtain ⟨a,H,L,g⟩ := TwinTriples.pair (h.toFace.chart h.root (by decide))
  have hv := (quiet 13 le_rfl).at_order hw.monic ho (by decide) 1
  rw [pow_one] at hv
  have ht := hh.congr (H := shiftY 1 (-a)) hv (by simp [shiftY])
  apply g.signal
  simpa [shiftY] using ht.shift (by decide) (by decide : 0 < 1) a

theorem sixPair (g : Routed P Q H z 2 3 90 30 70 30 5 2 10 3 6 ⟨70,10,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 1) (p := 1)
    (e := 15) (l := 3) (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  exact twoTriples h

end J2.ThreeSixty
