module

public import J2.ThreeNinetyOne.Eleven.MeanReduce
public import J2.ThreeNinetyOne.Eleven.UnitRows

/-! # A common nonzero direction for the reduced system -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good

variable {K : Type*} [Field K]
    {P Q R H U V W A B : Plane K} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}

open IsLocalRing

structure Direction (h : K[X]) (u v z : K) : Prop where
  unit : h.coeff 0 = 1
  active : u ≠ 0 ∨ v ≠ 0 ∨ z ≠ 0
  center : MeanAt h u v z
  second : Live 7 37 38 h (secondDrive h u v z)
  third : Live 6 31 33 h (thirdDrive h u v z)

theorem Direction.replace (x : Direction h u v z) (ha : Agree 49 g h) :
    Direction g u v z := by
  obtain ⟨r,s,j,hj,hn⟩ := x.second
  obtain ⟨r',s',j',hj',hn'⟩ := x.third
  have he := ha.lower (by decide : 43 ≤ 49)
  exact ⟨(ha.coeff (by decide : 0 < 49)).trans x.unit,x.active,
    x.center.replace (ha.lower (by decide)),⟨r,s,j,hj.replace ha (second_congr ha u v z),hn⟩,
    ⟨r',s',j',hj'.replace he (third_congr he u v z),hn'⟩⟩

/-- Keep the simultaneous source for both responses, including the six
additional coefficients. The root may have been truncated after scaling. -/
def Origin (h : K[X]) (u v z : K) : Prop :=
  ∃ (f g r d w l t : K[X]) (β z₀ J u₀ v₀ c e a b : K),
    Conditions f g r d w l t β z₀ J u₀ v₀ c e ∧ a ≠ 0 ∧ b ≠ 0 ∧
    Agree 49 h (C β⁻¹ * Good.dilate a r) ∧
    u = b*u₀ ∧ v = b*a*v₀ ∧ z = (b*a)^2*z₀

theorem Origin.scale (x : Origin h u v z) (ha : a ≠ 0) (hb : b ≠ 0) :
    Origin (Good.dilate a h) (b*u) (b*a*v) ((b*a)^2*z) := by
  obtain ⟨f,g,r,d,w,l,t,β,z₀,J,u₀,v₀,c,e,i,j,hx,hi,hj,hr,rfl,rfl,rfl⟩ := x
  have eq : Good.dilate a (Good.dilate i r) = Good.dilate (a*i) r := by
    ext k
    rw [coeff_dilate,coeff_dilate,coeff_dilate,mul_pow]
    ring
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hx,mul_ne_zero ha hi,mul_ne_zero hb hj,
    ?_,by ring,by ring,by ring⟩
  simpa only [map_mul,dilate_C,eq] using agree_dilate hr a

/-- The common parameters before and after specialization. Unlike the
projectivized responses, both equations here have nonzero sources. -/
structure Lifted (O : ValuationSubring K) (f g h : K[X]) (u v z : K)
    (F G H : Polynomial (ResidueField O)) (U V Z : ResidueField O) : Prop where
  small : RedPoly O f F
  large : RedPoly O g G
  root : RedPoly O h H
  unit : h.coeff 0 = 1
  df : f.natDegree ≤ 22
  dg : g.natDegree ≤ 27
  fourth : Agree 49 (h^4) f
  fifth : Agree 49 (h^5) g
  nonzero : u ≠ 0
  ru : Red O u U
  rv : Red O v V
  rz : Red O z Z
  active : U ≠ 0 ∨ V ≠ 0 ∨ Z ≠ 0
  center : MeanAt h u v z
  origin : Origin h u v z
  second : ∃ r s J, Response 7 37 38 h r s (secondDrive h u v z) J ∧ J ≠ 0
  third : ∃ r s J, Response 6 31 33 h r s (thirdDrive h u v z) J ∧ J ≠ 0

variable {d₁ : K[X]} [CharZero K] [IsAlgClosed K]

theorem Conditions.lift (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ (F G L H : Polynomial (ResidueField O)) (U V Z : ResidueField O),
      Model F G L ∧ Agree 49 (H^4) F ∧ Direction H U V Z ∧
      ∃ f g h u v z, Lifted O f g h u v z F G H U V Z := by
  obtain ⟨a,F,G,H,L,ha,h₀,hm,hF,hG,hh,hf⟩ := x.unit_rows (O:=O)
  have hn : u ≠ 0 := by
    intro he
    have hi := x.constant
    rw [he,mul_zero] at hi
    exact neg_ne_zero.mpr one_ne_zero hi.symm
  obtain ⟨b,U,V,Z,hb,hu,hv,hz,hp⟩ := red_parameters O hn a v z
  have hr : RedPoly O (H.map O.subtype) (H.map (residue O)) := ⟨H,rfl,rfl⟩
  have hx : MeanAt h u v z := by
    refine ⟨t,?_,x.absent⟩
    rw [← x.change,Agree,sub_neg_eq_add,mul_comm,add_comm]
    exact x.mean
  have hy := (hx.scale β⁻¹ b a).replace (hh.lower (by decide))
  obtain ⟨r,s,hs⟩ := x.toCoupled.second
  obtain ⟨r',s',hs'⟩ := x.toCoupled.third
  have ht : Agree 49 (secondDrive (H.map O.subtype) (b*u) (b*a*v) ((b*a)^2*z))
      (C (β⁻¹*b^2)*Good.dilate a (secondDrive h u v z)) := by
    rw [← second_scaled]
    exact second_congr hh _ _ _
  have ht' : Agree 43 (thirdDrive (H.map O.subtype) (b*u) (b*a*v) ((b*a)^2*z))
      (C (β⁻¹*b^3)*Good.dilate a (thirdDrive h u v z)) := by
    rw [← third_scaled]
    exact third_congr (hh.lower (by decide)) _ _ _
  refine ⟨_,_,_,_,U,V,Z,hm,hf,⟨by rw [coeff_map,h₀,map_one],hp,
    hy.reduce hr (by rw [coeff_map,h₀,map_one]) hu hv hz,
    hs.specialize x.jn ha (pow_ne_zero 2 hb) hr hh (red_second hr hu hv hz) ht,
    hs'.specialize (neg_ne_zero.mpr x.jn) ha (pow_ne_zero 3 hb) hr
      (hh.lower (by decide)) (red_third hr hu hv hz) ht'⟩,_,_,_,_,_,_,
      ⟨F,rfl,rfl⟩,⟨G,rfl,rfl⟩,hr,by rw [coeff_map,h₀,map_one],?_,?_,?_,?_,mul_ne_zero hb hn,hu,hv,hz,hp,hy,
        ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,x,ha,hb,hh,rfl,rfl,rfl⟩,
        ⟨_,_,_,(hs.scale β⁻¹ 1 a (pow_ne_zero 2 hb)).replace hh ht,?_⟩,
        ⟨_,_,_,(hs'.scale β⁻¹ 1 a (pow_ne_zero 3 hb)).replace
          (hh.lower (by decide)) ht',?_⟩⟩
  · rw [hF]
    exact (stretch_degree _ _).trans ((natDegree_C_mul_le _ _).trans x.df.le)
  · rw [hG]
    exact (stretch_degree _ _).trans ((natDegree_C_mul_le _ _).trans x.dg.le)
  · rw [hF]
    apply (hh.pow 4).trans
    rw [mul_pow,← map_pow C,map_mul (Good.dilate a),dilate_C,← map_pow (Good.dilate a)]
    exact (Agree.refl (C (β⁻¹^4))).mul (agree_dilate (x.fourth.symm.lower (by decide : 49 ≤ 55)) a)
  · rw [hG]
    apply (hh.pow 5).trans
    rw [mul_pow,← map_pow C,map_mul (Good.dilate a),dilate_C,← map_pow (Good.dilate a)]
    exact (Agree.refl (C (β⁻¹^5))).mul (agree_dilate x.fifth.symm a)
  · exact mul_ne_zero one_ne_zero (div_ne_zero
      (mul_ne_zero x.jn (pow_ne_zero _ ha)) (pow_ne_zero _ hb))
  exact mul_ne_zero one_ne_zero (div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr x.jn) (pow_ne_zero _ ha)) (pow_ne_zero _ hb))

theorem Conditions.specialize (x : Conditions f g h d₁ w l t β z J u v c d)
    (O : ValuationSubring K) [CharP (ResidueField O) 7] :
    ∃ (F G L H : Polynomial (ResidueField O)) (U V Z : ResidueField O),
      Model F G L ∧ Agree 49 (H^4) F ∧ Direction H U V Z := by
  obtain ⟨F,G,L,H,U,V,Z,hm,hf,hd,_⟩ := x.lift O
  exact ⟨F,G,L,H,U,V,Z,hm,hf,hd⟩

end J2.ThreeNinetyOne.Eleven
