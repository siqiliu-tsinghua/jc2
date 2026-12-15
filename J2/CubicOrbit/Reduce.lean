module

public import J2.CubicOrbit.Infinity
public import J2.Good.Primitive
public import J2.Good.Horner
public import J2.Good.Balance

/-! # The normalized cubic and both companion polynomials have integral coefficients -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {A H G L F : K[X]} {a b c d z : K} {i j n : ℕ}

open Good IsLocalRing
variable {O : ValuationSubring K} {A' H' G' L' : Polynomial (ResidueField O)}

theorem Balance.scale (h : Balance A H G L) (z : K) :
    Balance (Good.dilate z A) (Good.dilate z H) (Good.dilate z G) (Good.dilate z L) := by
  refine ⟨by simp [coeff_dilate,h.a0],by simp [coeff_dilate,h.h0],
    by simp [coeff_dilate,h.g0],by simp [coeff_dilate,h.l0],
    (dilate_degree ..).trans h.da,(dilate_degree ..).trans h.dh,
    (dilate_degree ..).trans h.dg,(dilate_degree ..).trans h.dl,?_,?_⟩
  · have he := map_dvd (Good.dilate z) h.first
    rw [← bracket_eq,← bracket_dilate,map_mul,map_pow,map_pow,Good.dilate_X,mul_pow] at he
    exact (dvd_mul_left _ _).trans he
  simpa only [← bracket_eq,← bracket_dilate,map_mul,map_pow,map_sub,map_ofNat]
    using congrArg (Good.dilate z) h.second

theorem Balance.specialize (h : Balance A H G L) (ha : RedPoly O A A')
    (hh : RedPoly O H H') (hg : RedPoly O G G') (hl : RedPoly O L L') :
    Balance A' H' G' L' := by
  have hf := (ha.pow 6).mul hh
  have hr := RedPoly.ofNat O 17
  exact ⟨(ha.coeff _).eq (Red.one O) h.a0,(hh.coeff _).eq (Red.one O) h.h0,
    (hg.coeff _).eq (Red.one O) h.g0,(hl.coeff _).eq (Red.one O) h.l0,ha.degree h.da,
    hh.degree h.dh,hg.degree h.dg,hl.degree h.dl,
    ((RedPoly.var O).pow _).dvd (hf.theta hg 3 2) (monic_X_pow _) h.first,
    ((hr.mul (hf.mul hl)).sub (hf.theta hl 3 1)).eq (hr.mul ((ha.pow 5).mul hg)) h.second⟩

theorem undilate {z' : ResidueField O} (hz : Red O z z') (hn : z' ≠ 0)
    (ha : RedPoly O (Good.dilate z H) H') : RedPoly O H (Good.dilate z'⁻¹ H') := by
  have he := ha.dilate (hz.inv hn)
  have hh : Good.dilate z⁻¹ (Good.dilate z H) = H := by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,mul_inv_cancel₀ (hz.ne hn),one_pow,mul_one]
  rwa [hh] at he

theorem reduction [IsAlgClosed K] [CharP (ResidueField O) 61] (h : Balance (1-X) H G L) :
    ∃ H' G' L', RedPoly O H H' ∧ Balance (1-X) H' G' L' := by
  let f : Fin 4 → K[X] := ![1-X,H,G,L]
  have hf (i : Fin 4) : (f i).natDegree ≤ 13 := by
    fin_cases i
    · exact h.da.trans (by decide)
    · exact h.dh.trans (by decide)
    · exact h.dg
    exact h.dl.trans (by decide)
  have h₀ (i : Fin 4) : (f i).coeff 0 = 1 := by
    fin_cases i
    · exact h.a0
    · exact h.h0
    · exact h.g0
    exact h.l0
  obtain ⟨z,v,_,hw,i,j,hj,hx⟩ := integral_family O f hf h₀
    ⟨0,one_sub_degree.trans_ne (by decide)⟩
  let W (i : Fin 4) := (v i).map (residue O)
  have hv (i : Fin 4) : RedPoly O (Good.dilate z (f i)) (W i) := ⟨_,hw i,rfl⟩
  let b := -(W 0).coeff 1
  have hb : Red O z b := by
    have hd := ((hv 0).coeff 1).neg
    simpa [f,b,coeff_dilate,Polynomial.coeff_one] using hd
  have he : W 0 = 1-C b*X := (hv 0).eq
    ((RedPoly.one O).sub (hb.const.mul (RedPoly.var O))) (by simp [f])
  have hn : b ≠ 0 := by
    intro hz
    rw [hz,map_zero,zero_mul,sub_zero] at he
    have hs := (h.scale z).specialize (hv 0) (hv 1) (hv 2) (hv 3)
    rw [he] at hs
    obtain ⟨ht,hg,hl⟩ := constant hs
    have hh : W i = 1 := by fin_cases i <;> assumption
    have hi : (W i).coeff j = 1 := by rw [show W i = _ from rfl,coeff_map,hx,map_one]
    rw [hh,Polynomial.coeff_one,ite_eq_right hj] at hi
    exact zero_ne_one hi
  have hh := undilate hb hn (hv 1)
  exact ⟨_,_,_,hh,h.specialize ((RedPoly.one O).sub (RedPoly.var O))
    hh (undilate hb hn (hv 2)) (undilate hb hn (hv 3))⟩

theorem specialize [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 61]
    (h : Mother H 3) :
    ∃ H' G' L', RedPoly O H (reflect 3 H') ∧ Balance (1-X) H' G' L' := by
  obtain ⟨G,L,hb⟩ := balance h
  obtain ⟨H',G',L',hr,hs⟩ := reduction (O := O) hb
  refine ⟨H',G',L',RedPoly.of_coeff (fun j => ?_),hs⟩
  have he := hr.coeff (revAt 3 j)
  rw [reverse,h.degree,← coeff_reflect,reflect_reflect] at he
  rw [coeff_reflect]
  exact he

end J2.CubicOrbit
