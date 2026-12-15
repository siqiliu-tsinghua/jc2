module

public import J2.DoubleSeven.Frame

/-! # Bounding the degrees in the common offset and the variance -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check.Bezout3

variable {K L : Type*} [CommRing K] [CommRing L]

namespace Frame

variable {z w : K → K} {a b c d : K → K → K} {r s : K}

theorem linear (hz : Line z) (hw : Line w) :
    Line (fun x => response₁ r s (z x) (w x)) :=
  (((hz.scale _).sub (.const _)).add (.const _)).add (hw.scale _)

theorem quadratic (hz : Line z) (hw : Line w) :
    Surface (fun x _ => response₂ r s (z x) (w x)) := by
  simp only [response₂,sq]
  exact ((((((hz.mul hz.flat).scale _).add ((hz.scale _).mul hw.flat)).add
    (hz.scale _).flat.surface).add ((hw.mul hw.flat).scale _)).sub
      (hw.scale _).flat.surface).add (Line.const _).flat.surface

theorem curve (hz : Line z) (hw : Line w)
    (ha : Flat a) (hb : Flat b) (hc : Flat c) (hd : Flat d) :
    Surface (fun x l => residual r s (z x) (w x) (a x l) (b x l) (c x l) (d x l)) :=
  ((((hb.add (ha.scale _)).scale _).add (hc.scale _)).surface.add
    ((hd.surface.add (hz.mul ha)).scale _)).add (quadratic hz hw)

variable (p : Frame K)

theorem lineX : Line p.x := (Line.id.sub (.const _)).scale _
theorem lineY : Line p.y := (Line.id.scale _).sub (.const _)
theorem line₀ : Line p.z₀ := ((p.lineX.add (.const _)).sub (.const _)).sub (.const _)
theorem line₁ : Line p.z₁ := ((p.lineY.add (.const _)).add (.const _)).scale _
theorem slope₀ : Line p.w₀ := ((p.line₀.add (.const _)).sub (.const _)).scale _
theorem slope₁ : Line p.w₁ := ((p.line₁.add (.const _)).sub (.const _)).scale _

theorem flat₀ : Flat p.q₀ :=
  (((Flat.snd.add (Line.const _).flat).scale _).add
    (linear p.line₀ p.slope₀).flat).sub (Line.const _).flat
theorem flat₁ : Flat p.q₁ :=
  (((Flat.snd.sub (Line.const _).flat).scale _).add
    ((linear p.line₁ p.slope₁).scale _).flat).add (Line.const _).flat
theorem flatT : Flat p.t := p.flat₁.sub p.flat₀

theorem low_deg : Surface p.low :=
  curve p.line₀ p.slope₀ (.add .snd (Line.const _).flat)
    (((p.lineX.flat.add .snd).scale _).sub ((p.lineY.flat.add .snd).scale _)) .snd
    (p.flat₀.sub p.flatT)

theorem high_deg : Surface p.high :=
  curve p.line₁ p.slope₁ ((Flat.snd.sub (Line.const _).flat).scale _)
    ((((p.lineY.flat.add .snd).scale _).sub (p.lineX.flat.add .snd)).scale _) (.scale .snd _)
    ((p.flat₀.add (p.flatT.scale _)).scale _)

theorem skew_deg : Cross p.skew := by
  unfold skew slopeSkew
  simp only [mul_comm (b := -p.h^2*(p.u-1)+p.h^2+p.h*(p.r-1)-p.h)]
  exact ((((Line.id.scale _).flat.add (Flat.snd.scale _)).add
    (p.flatT.scale _)).scale _).cross _

theorem vanishes {A l : K} (h₀ : p.low A l = 0) (h₁ : p.high A l = 0)
    (h₂ : p.skew A l = 0) : p.test = 0 :=
  triple_zero p.low_deg p.high_deg p.skew_deg h₀ h₁ h₂

end Frame

end Extra

end J2.DoubleSeven
