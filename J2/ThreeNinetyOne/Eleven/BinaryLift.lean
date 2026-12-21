module

public import J2.ThreeNinetyOne.Eleven.BinaryGap
public import J2.Good.Horner

/-! # The quadratic approximation and the fourth root prior to reduction -/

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


variable [CharP (ResidueField O) 7] [CharZero K]

theorem center (hf : RedPoly O f (L 1^2)) (h₀ : f.coeff 0 = 1) :
    ∃ b p : K, Red O b 1 ∧ Red O p 0 ∧ Agree 3 f (quad b p) := by
  have hx := hf.coeff 1
  have hy := hf.coeff 2
  norm_num [lin_coeff,Nat.choose] at hx hy
  let b := f.coeff 1/2
  have hb : Red O b 1 := hx.solve (Red.ofNat O 2)
    (by exact_mod_cast (natCast_nonzero (K := ResidueField O) (p:=7) (by decide : 0 < 2) (by decide)))
    (by unfold b; field_simp) (by ring)
  refine ⟨b,f.coeff 2-b^2,hb,by simpa using hy.sub (hb.pow 2),?_⟩
  apply Agree.of_coeff
  intro i hi
  rw [quad,coeff_add,lin_coeff,coeff_C_mul_X_pow]
  interval_cases i <;> norm_num [Nat.choose,h₀,b]
  ring

theorem lifted [IsAlgClosed K] (hf : RedPoly O f (L 1^2)) (hh : RedPoly O h H)
    (h₀ : h.coeff 0 = 1) (df : f.natDegree ≤ 22) (dg : g.natDegree ≤ 27)
    (hf' : Agree 49 (h^4) f) (hg' : Agree 49 (h^5) g)
    (hb : Red O b 1) (hp : Red O p 0) (hq : Agree 3 f (quad b p)) :
    ∃ y R, Red O ((7:K)⁻¹*p^14) y ∧ RedPoly O (C (7:K)⁻¹*(f-quad b p)) R := by
  obtain ⟨d,e,P,Q,hd,he,hP,hQ,ha⟩ :=
    projective_pair (residue O) (by norm_num : (7:K) ≠ 0) (f-quad b p) (C (p^14))
  have hj : Red O (d*7) (residue O e) := ⟨e,he,rfl⟩
  have hr : RedPoly O (C d*(f-quad b p)) (P.map (residue O)) := ⟨P,hP,rfl⟩
  rw [← map_mul] at hQ
  obtain ⟨hy,hq'⟩ := (show RedPoly O (C (d*p^14)) (Q.map (residue O)) from ⟨Q,hQ,rfl⟩).of_const
  have hn : residue O e ≠ 0 := by
    intro hz
    rw [hz] at hj
    obtain ⟨hu,hv⟩ := lost_scale hf hh h₀ df dg hf' hg' hb hp hq hr hy hj
    rcases ha with ha|ha|ha
    · exact ha hz
    · exact ha hu
    exact ha (by rw [hq',hv,map_zero])
  have hm := hj.inv hn
  have hu := hm.const.mul hr
  have hv := hm.mul hy
  rw [← mul_assoc,← map_mul,show (d*7)⁻¹*d = (7:K)⁻¹ by field_simp] at hu
  rw [← mul_assoc,show (d*7)⁻¹*d = (7:K)⁻¹ by field_simp] at hv
  exact ⟨_,_,hv,hu⟩

omit [CharP (ResidueField O) 7] in
theorem root_approx (hf : RedPoly O f (L 1^2)) (hh : RedPoly O h H)
    (h₀ : h.coeff 0 = 1) (hf' : Agree 49 (h^4) f)
    (hb : Red O b 1) (hp : Red O p 0) (hr : RedPoly O (C (7:K)⁻¹*(f-quad b p)) R) :
    ∃ w W, RedPoly O w W ∧ Agree 49 h (quad b p^37+7*w) := by
  obtain ⟨w,W,hw,hw'⟩ := lift_forty_nine hh h₀
  have hu := (red_scaled_pow hf (red_quad hb hp) hr 37).sub (hh.mul hw)
  refine ⟨_,_,hu,?_⟩
  have he := (hf'.symm.pow 37)
  rw [← pow_mul,show 4*37 = 1+147 by decide,pow_add,pow_one] at he
  have ha := he.trans ((Agree.refl h).mul hw')
  have hx : (7:K[X])*C (7:K)⁻¹ = 1 := by
    rw [← map_ofNat C 7,← map_mul,mul_inv_cancel₀ (by norm_num : (7:K) ≠ 0),map_one]
  rw [show quad b p^37+7*(C (7:K)⁻¹*(f^37-quad b p^37)-h*w) = f^37-7*h*w by
    rw [mul_sub,← mul_assoc,hx]; ring]
  apply Agree.symm
  have he' := ha.sub (Agree.refl (7*h*w))
  rw [show h*(1+7*w)-7*h*w = h by ring] at he'
  exact he'

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
