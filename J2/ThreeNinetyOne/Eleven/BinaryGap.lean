module

public import J2.ThreeNinetyOne.Eleven.SevenPower
public import J2.ThreeNinetyOne.Eleven.BinaryWeights
public import J2.ThreeNinetyOne.Eleven.Quadratic

/-! # The twenty-one upper coefficients of the thirty-eighth power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


variable [CharP (ResidueField O) 7]

theorem tight_gap (hR : R.natDegree ≤ 22) (hl : X^3 ∣ R)
    (he : ∀ i, 28 ≤ i → i ≤ 48 →
      ((38:Polynomial (ResidueField O))*(L 1^2)^37*R).coeff i +
       ((weight 38 0 i 14 % 7:ℕ):ResidueField O)*y = 0) :
    R = 0 ∧ y = 0 := by
  let A := L (1:ResidueField O)
  have hn : ((38:ℕ):ResidueField O) ≠ 0 :=
    by rw [Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hu : (38:Polynomial (ResidueField O)) ≠ 0 := by
    simpa only [map_ofNat,map_natCast,Nat.cast_ofNat] using C_ne_zero.mpr hn
  have ha : A.natDegree = 1 := by
    simp [A,linear,add_comm (1:Polynomial (ResidueField O))]
  have ht : Agree 49 (A^49) 1 := by
    rw [Agree,show A^49 = 1+C ((1:ResidueField O)^49)*X^49 from line_pow _,
      add_sub_cancel_left]
    exact dvd_mul_left _ _
  have hw : Agree 49 (38*(A^2)^37*R) (38*A^25*R) := by
    rw [← pow_mul,show 2*37 = 25+49 by decide,pow_add]
    simpa only [mul_one] using ((Agree.refl 38).mul ((Agree.refl (A^25)).mul ht)).mul
      (Agree.refl R)
  have hj (i : ℕ) (hi : 28 ≤ i) (hi' : i ≤ 48) :
      (38*A^25*R).coeff i+((weight 38 0 i 14%7:ℕ):ResidueField O)*y = 0 := by
    rw [← hw.coeff (by omega)]
    exact he i hi hi'
  have hd : (38*A^25*R).natDegree ≤ 47 := by
    apply natDegree_mul_le.trans
    apply Nat.add_le_add _ hR
    apply natDegree_mul_le.trans
    rw [natDegree_pow,ha,natDegree_ofNat]
  have hy : y = 0 := by
    have hh := hj 48 (by decide) le_rfl
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 47 < 48)),zero_add,
      quadratics.2] at hh
    exact (mul_eq_zero.mp hh).resolve_left (natCast_nonzero (by decide) (by decide : 3 < 7))
  refine ⟨?_,hy⟩
  by_contra hr
  have hd' : (38*A^25*R).natDegree = 25+R.natDegree := by
    have hx : A^25 ≠ 0 := pow_ne_zero 25 (linear_ne _)
    rw [natDegree_mul (mul_ne_zero hu hx) hr,natDegree_mul hu hx,natDegree_pow,ha,natDegree_ofNat]
  have hl' := natDegree_le_of_dvd hl hr
  rw [natDegree_X_pow] at hl'
  have hx := hj (38*A^25*R).natDegree (by omega) (by omega)
  rw [hy,mul_zero,add_zero,coeff_natDegree] at hx
  exact leadingCoeff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu
    (pow_ne_zero 25 (linear_ne _))) hr) hx

theorem lost_scale (hf : RedPoly O f (L 1^2)) (hh : RedPoly O h H)
    (h₀ : h.coeff 0 = 1) (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hf' : Agree 49 (h^4) f) (hg' : Agree 49 (h^5) g)
    (hb : Red O b 1) (hp : Red O p 0) (hq : Agree 3 f (quad b p))
    (hR : RedPoly O (C d*(f-quad b p)) R) (hy : Red O (d*p^14) y)
    (hz : Red O (d*7) 0) : R = 0 ∧ y = 0 := by
  obtain ⟨w,W,hw,he⟩ := lift_forty_nine hh h₀
  have hr := red_scaled_pow hf (red_quad hb hp) hR 38
  have hv : Agree 49 (C d*(f^38-h^5)) (C (d*7)*(h^5*w)) := by
    have hs : Agree 49 (f^38) (h^5*(1+7*w)) := by
      apply (hf'.symm.pow 38).trans
      rw [← pow_mul,show 4*38 = 5+147 by decide,pow_add]
      exact (Agree.refl _).mul he
    apply ((Agree.refl _).mul (hs.sub (Agree.refl _))).trans
    rw [map_mul,map_ofNat,show C d*(h^5*(1+7*w)-h^5) = C d*7*(h^5*w) by ring]
    exact Agree.refl _
  apply tight_gap
  · apply hR.degree
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le df ?_))
    unfold quad linear
    compute_degree
    decide
  · apply X_pow_dvd_iff.mpr
    intro i hi
    apply (hR.coeff i).of_eq_zero
    rw [coeff_C_mul,coeff_sub,hq.coeff hi,sub_self,mul_zero]
  intro i hi hi'
  have hw' := (hr.coeff i).add (quad_gap hb hp hz hy hi hi')
  rw [Nat.cast_ofNat] at hw'
  have hu := (hz.const.mul ((hh.pow 5).mul hw)).coeff i
  rw [map_zero,zero_mul,coeff_zero] at hu
  apply hw'.eq hu
  rw [← hv.coeff (by omega),coeff_C_mul,coeff_C_mul,coeff_sub,coeff_sub,
    hg'.coeff (by omega),coeff_eq_zero_of_natDegree_lt (show g.natDegree < i by omega)]
  ring

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
