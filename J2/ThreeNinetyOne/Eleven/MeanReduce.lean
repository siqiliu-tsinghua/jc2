module

public import J2.ThreeNinetyOne.Eleven.ResponseReduce
public import J2.ThreeNinetyOne.Eleven.MeanWeight

/-! # Specialization of the missing coefficient in the symmetric chart -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

open IsLocalRing

theorem missingMean.congr (hm : missingMean t z) (he : Agree 6 f t) : missingMean f z := by
  have hw : Agree 6 (weight f z) (weight t z) := (he.pow 2).sub (.refl _)
  exact (((he.mul (hw.pow 3)).mul (hw.sub hw.radial)).coeff (by decide : 5 < 6)).trans hm

theorem missingMean.scale (hm : missingMean t z) (b d : K) :
    missingMean (C b*Good.dilate d t) ((b*d)^2*z) := by
  have hw : weight (C b*Good.dilate d t) ((b*d)^2*z) = C (b^2)*Good.dilate d (weight t z) := by
    simp only [weight,map_pow,map_sub,map_mul,dilate_X,dilate_C]
    ring
  unfold missingMean
  dsimp only
  rw [hw,radial_scaled]
  have he (F : K[X]) :
      C b*Good.dilate d t*(C (b^2)*Good.dilate d F)^3*(C (b^2)*Good.dilate d F-C (b^2)*Good.dilate d (GD.radial F)) =
        C (b^9)*Good.dilate d (t*F^3*(F-GD.radial F)) := by
    simp only [map_pow,map_mul,map_sub]
    ring
  rw [he,coeff_C_mul,coeff_dilate,show (t*weight t z^3*
    (weight t z-GD.radial (weight t z))).coeff 5 = 0 from hm,zero_mul,mul_zero]

theorem missingMean.reduce {O : ValuationSubring K} {F : Polynomial (ResidueField O)}
    {Z : ResidueField O} (hm : missingMean t z) (ht : RedPoly O t F) (hz : Red O z Z) :
    missingMean F Z := by
  have hw : RedPoly O (weight t z) (weight F Z) :=
    (ht.pow 2).sub (hz.const.mul ((RedPoly.var O).pow 2))
  exact ((((ht.mul (hw.pow 3)).mul (hw.sub hw.radial)).coeff 5).eq (Red.zero O) hm)

/-- The first displacement after division by a unit. Only its first six
coefficients enter the missing term. -/
def MeanAt (h : K[X]) (u v z : K) : Prop :=
  ∃ t, Agree 6 (t*h) (-drift 6 1 u v h) ∧ missingMean t z

theorem MeanAt.replace (hm : MeanAt h u v z) (he : Agree 6 g h) : MeanAt g u v z := by
  obtain ⟨t,ht,ha⟩ := hm
  refine ⟨t,(((Agree.refl t).mul he).trans ht).trans ?_,ha⟩
  simpa only [zero_sub] using (Agree.refl 0).sub (drift_congr he.symm 6 1 u v)

theorem MeanAt.scale (hm : MeanAt h u v z) (a b d : K) :
    MeanAt (C a*Good.dilate d h) (b*u) (b*d*v) ((b*d)^2*z) := by
  obtain ⟨t,ht,ha⟩ := hm
  refine ⟨_,?_,ha.scale b d⟩
  rw [drift_scaled]
  have he := (Agree.refl (C (a*b))).mul (agree_dilate ht d)
  rw [map_mul,map_mul,map_neg] at he
  rw [map_mul]
  convert he using 1 <;> ring

theorem MeanAt.reduce {O : ValuationSubring K} {F : Polynomial (ResidueField O)}
    {U V Z : ResidueField O} (hm : MeanAt h u v z)
    (hh : RedPoly O h F) (hh₀ : h.coeff 0 = 1)
    (hu : Red O u U) (hv : Red O v V) (hz : Red O z Z) : MeanAt F U V Z := by
  obtain ⟨t,ht,ha⟩ := hm
  have hr := (red_drift hh hu hv 6 1).neg
  obtain ⟨H,hH,hH'⟩ := hh
  obtain ⟨D,hD,hD'⟩ := hr
  have hx : H.coeff 0 = 1 := O.subtype_injective (by
    rw [← coeff_map,hH,hh₀,map_one])
  obtain ⟨T,hT⟩ := integral_jet O.subtype hx (u:=t) (q:=6) (g:=D) (by
    rw [hH,hD]; exact ht)
  have hy : RedPoly O (T.map O.subtype) (T.map (residue O)) := ⟨T,rfl,rfl⟩
  exact ⟨_,(hy.mul ⟨H,hH,hH'⟩).agree ⟨D,hD,hD'⟩
    ((hT.mul (Agree.refl h)).trans ht),(ha.congr hT).reduce hy hz⟩

end J2.ThreeNinetyOne.Eleven
