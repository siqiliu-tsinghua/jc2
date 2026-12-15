module

public import J2.Fourteen.Partner

/-! # Low coefficients of the fourth root as integral powers modulo twenty-five -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

theorem five_step (u v : R) : 5 ∣ (u+v)^5-(u^5+v^5) := by
  refine ⟨u^4*v+2*u^3*v^2+2*u^2*v^3+u*v^4,?_⟩
  ring

theorem second_step (u v : R) : 5 ∣ (u+v)^25-(u^25+v^25) := by
  have ht := (five_step u v).trans (sub_dvd_pow_sub_pow ((u+v)^5) (u^5+v^5) 5)
  have hs := dvd_add ht (five_step (u^5) (v^5))
  rw [sub_add_sub_cancel,← pow_mul,← pow_mul,← pow_mul] at hs
  exact hs

theorem fixed_step (h : 5 ∣ a-b) (hz : (25:R) = 0) : a^5 = b^5 := by
  obtain ⟨x,hx⟩ := h
  rw [sub_eq_iff_eq_add'.mp hx]
  have he : (b+5*x)^5-b^5 = 25*(b^4*x+10*b^3*x^2+50*b^2*x^3+125*b*x^4+125*x^5) := by ring
  rwa [hz,zero_mul,sub_eq_zero] at he

theorem unit_jet (hw : w.coeff 0 = 1) (n : ℕ) :
    Agree 25 ((1+(w-1)^25)^n) 1 := by
  have hd : X ∣ w-1 := X_dvd_iff.mpr (by rw [coeff_sub,hw,coeff_one_zero,sub_self])
  have hu : Agree 25 (1+(w-1)^25) 1 := by
    rw [Agree,add_sub_cancel_left]
    exact pow_dvd_pow_of_dvd hd _
  simpa only [one_pow] using hu.pow n

theorem Stem.powers25 [CharP R 25] (h : Stem f g w) :
    Agree 25 w (f^94) ∧ Agree 25 (w^7) (f^33) := by
  have hz : (25:R[X]) = 0 := by simpa using CharP.cast_eq_zero R[X] 25
  have hd := second_step (1:R[X]) (w-1)
  rw [add_sub_cancel,one_pow] at hd
  have hh : Agree 25 (w^125) 1 := by
    rw [show 125 = 25*5 by decide,pow_mul,fixed_step hd hz]
    exact unit_jet h.unit _
  constructor
  · have he := (hh.pow 3).mul (.refl w)
    rw [one_pow,one_mul,← pow_mul,← pow_succ] at he
    refine he.symm.trans ?_
    rw [show 125*3+1 = 4*94 by decide,pow_mul]
    exact h.fourth.pow _
  have he := hh.mul (.refl (w^7))
  rw [one_mul,← pow_add] at he
  refine he.symm.trans ?_
  rw [show 125+7 = 4*33 by decide,pow_mul]
  exact h.fourth.pow _

theorem Stem.powers5 [CharP R 5] (h : Stem f g w) :
    Agree 25 w (f^19) ∧ Agree 25 (w^7) (f^8) := by
  have hh : Agree 25 (w^25) 1 := by
    have he : (1+(w-1))^(5^2) = 1+(w-1)^25 := by
      rw [add_pow_char_pow _ _ 5,one_pow,show (5:ℕ)^2 = 25 by decide]
    rw [add_sub_cancel,show (5:ℕ)^2 = 25 by decide] at he
    simpa only [pow_one,← he] using unit_jet h.unit 1
  constructor
  · have he := (hh.pow 3).mul (.refl w)
    rw [one_pow,one_mul,← pow_mul,← pow_succ] at he
    refine he.symm.trans ?_
    rw [show 25*3+1 = 4*19 by decide,pow_mul]
    exact h.fourth.pow _
  have he := hh.mul (.refl (w^7))
  rw [one_mul,← pow_add] at he
  refine he.symm.trans ?_
  rw [show 25+7 = 4*8 by decide,pow_mul]
  exact h.fourth.pow _

theorem Stem.companion5 [CharP R 5] (h : Stem f g w) (hf : Agree 25 (f^5) 1) : g = 1 := by
  have hv : Agree 25 (w^5) 1 := by
    refine (h.powers5.1.pow 5).trans ?_
    rw [← pow_mul,mul_comm 19 5,pow_mul]
    simpa only [one_pow] using hf.pow 19
  ext i
  by_cases hi : i < 25
  · exact (h.fifth.symm.trans hv).coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (h.degree₂.trans_lt (by omega)),coeff_one,
    ite_eq_right (by omega)]

end J2.Fourteen
