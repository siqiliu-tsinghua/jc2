module

public import J2.ThreeNinetyOne.Eleven.ResponseScale
public import J2.Good.Family

/-! # Specialization of the two homogeneous differential equations -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial IsLocalRing GD Good

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {h g r s T : K[X]} {H G R S L : Polynomial (ResidueField O)}
    {J u v z a b d α : K} {j₀ U V Z : ResidueField O} {n i j m e k : ℕ}

theorem Good.RedPoly.agree (hh : RedPoly O h H) (hg : RedPoly O g G) (ha : Agree n h g) :
    Agree n H G :=
  Agree.of_coeff fun i hi => (hh.coeff i).eq (hg.coeff i) (ha.coeff hi)

theorem Good.RedPoly.radial (hh : RedPoly O h H) :
    RedPoly O (GD.radial h) (GD.radial H) := (RedPoly.var O).mul hh.deriv

namespace ThreeNinetyOne.Eleven

theorem red_drift (hh : RedPoly O h H) (hu : Red O u U) (hv : Red O v V) (i j : ℕ) :
    RedPoly O (drift i j u v h) (drift i j U V H) := by
  have ha := hu.const.add (hv.const.mul (.var O))
  have hb := ((RedPoly.ofNat O 5).mul hu.const).add
    (((RedPoly.ofNat O 4).mul hv.const).mul (.var O))
  exact (((RedPoly.ofNat O 8).mul ha).mul hh.radial).add
    ((((RedPoly.nat O j).mul hb).sub (((RedPoly.ofNat O 8).mul (.nat O i)).mul ha)).mul hh)

theorem red_second (hh : RedPoly O h H) (hu : Red O u U) (hv : Red O v V) (hz : Red O z Z) :
    RedPoly O (secondDrive h u v z) (secondDrive H U V Z) := by
  have ha := red_drift (red_drift hh hu hv 6 1) hu hv 6 0
  exact ha.sub (((Red.ofNat O 2).mul hz).const.mul
    (((RedPoly.var O).pow 2).mul (hh.radial.sub ((RedPoly.ofNat O 5).mul hh))))

theorem red_third (hh : RedPoly O h H) (hu : Red O u U) (hv : Red O v V) (hz : Red O z Z) :
    RedPoly O (thirdDrive h u v z) (thirdDrive H U V Z) := by
  have ha := red_drift (red_drift hh hu hv 6 1) hu hv 6 0
  have hb := ((RedPoly.ofNat O 5).mul hu.const).add
    (((RedPoly.ofNat O 4).mul hv.const).mul (.var O))
  exact (((red_drift ha hu hv 6 0).sub (hb.mul ha)).sub
    ((((Red.ofNat O 12).mul hu).mul hz).const.mul (((RedPoly.var O).pow 2).mul hh))).sub
    ((((Red.ofNat O 24).mul hv).mul hz).const.mul
      (((RedPoly.var O).pow 3).mul (hh.radial.sub ((RedPoly.ofNat O 5).mul hh))))

theorem Response.reduce (a : Response m e k h r s T J)
    (hh : RedPoly O h H) (hr : RedPoly O r R) (hs : RedPoly O s S)
    (ht : RedPoly O T L) (hj : Red O J j₀) : Response m e k H R S L j₀ :=
  ⟨hr.degree a.dr,hs.degree a.ds,hr.radial.eq ((RedPoly.nat O m).mul hs) a.deriv,
    (((hh.coeff 0).pow m).const.mul hr).agree ((hr.coeff 0).const.mul (hh.pow m)) a.low,
    ((hh.mul hs).sub (hh.radial.mul hr)).agree
      ((hj.const.mul ((RedPoly.var O).pow e)).mul ht) a.equation⟩

/-- A response with at least one nonzero coordinate, including the source. -/
def Live (m e k : ℕ) (h T : K[X]) : Prop :=
  ∃ (r s : K[X]) (J : K), Response m e k h r s T J ∧ (J ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0)

theorem Response.specialize [IsAlgClosed K] (hs : Response m e k h r s T J)
    (hj : J ≠ 0) (hd : d ≠ 0) (hn : α ≠ 0)
    (hh : RedPoly O g H) (he : Agree (e+12) g (C a*Good.dilate d h))
    {t : K[X]} (ht : RedPoly O t L) (ht' : Agree (e+12) t (C (a*α)*Good.dilate d T)) :
    Live m e k H L := by
  have hc : J*d^e/α ≠ 0 := div_ne_zero (mul_ne_zero hj (pow_ne_zero _ hd)) hn
  obtain ⟨b,j,R,S,_,hj',hr,hs',hp⟩ := projective_pair (residue O) hc (Good.dilate d r) (Good.dilate d s)
  exact ⟨_,_,_,((hs.scale a b d hn).replace he ht').reduce hh
    ⟨R,hr,rfl⟩ ⟨S,hs',rfl⟩ ht ⟨j,hj',rfl⟩,hp⟩

theorem red_parameters [IsAlgClosed K] (O : ValuationSubring K) (hu : u ≠ 0) (d v z : K) :
    ∃ (b : K) (U V Z : ResidueField O), b ≠ 0 ∧
      Red O (b*u) U ∧ Red O (b*d*v) V ∧ Red O ((b*d)^2*z) Z ∧
      (U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0) := by
  obtain ⟨b,U,V,Z,hb,hu',hv,hz,hp⟩ :=
    weighted_pair O hu (C (d*v)) (C (d^2*z))
  rw [← map_mul,← mul_assoc] at hv
  rw [← map_mul,← mul_assoc,← mul_pow] at hz
  obtain ⟨hv,hV⟩ := hv.of_const
  obtain ⟨hz,hZ⟩ := hz.of_const
  refine ⟨b,U,_,_,hb,hu',hv,hz,?_⟩
  exact hp.imp_right fun o => o.imp (fun h e => h (by rw [hV,e,map_zero]))
    (fun h e => h (by rw [hZ,e,map_zero]))

end ThreeNinetyOne.Eleven
end J2
