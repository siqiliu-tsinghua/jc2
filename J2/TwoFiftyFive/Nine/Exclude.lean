module

public import J2.TwoFiftyFive.Nine.Detect

/-! # Returning the five-coefficient contradiction to the unnormalized sheet -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial GD Ninefold

variable {K : Type*} [Field K] {g l u v : Polynomial K} {L : K}

theorem test_agree (h : Agree 10 u v) : test u = test v := by
  rw [test,test,h.coeff (by decide : 5 < 10),h.coeff (by decide : 6 < 10),
    h.coeff (by decide : 7 < 10),h.coeff (by decide : 8 < 10),h.coeff (by decide : 9 < 10)]

theorem test_scale (u : Polynomial K) (a d : K) :
    test (C a*Good.dilate d u) = a^8*d^54*test u := by
  simp only [test,coeff_C_mul,Good.coeff_dilate,obstruction,cubic,minor,Moment.hankel,Moment.skew]
  ring

theorem Terminal.normalize (h : Terminal g l u L) :
    ∃ f q : Polynomial K, ∃ a J : K,
      Corner f q J ∧ Agree 10 q (f*(C a*u)) := by
  let b := (g.eval 0)⁻¹
  let c := (l.eval 0)⁻¹
  have hg := h.unit
  have hl := h.unit'
  rw [coeff_zero_eq_eval_zero] at hg hl
  have hb : b ≠ 0 := inv_ne_zero hg
  have hc : c ≠ 0 := inv_ne_zero hl
  refine ⟨C b*g,C c*l,c/b,-b*c*L,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [natDegree_C_mul hb]; exact h.first
  · rw [natDegree_C_mul hc]; exact h.second
  · rw [eval_mul,eval_C,inv_mul_cancel₀ hg]
  · rw [eval_mul,eval_C,inv_mul_cancel₀ hl]
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hc) h.source
  · have he := h.initial
    rw [bracket] at he
    norm_num [theta,GD.radial,derivative_C_mul]
    linear_combination -C b*C c*X*he
  have he : C b*g*(C (c/b)*u) = C c*(g*u) := by
    rw [mul_mul_mul_comm,← map_mul,mul_div_cancel₀ _ hb]
  rw [he,Agree,← mul_sub]
  exact dvd_mul_of_dvd_right h.quotient _

theorem Terminal.impossible [CharZero K] [IsAlgClosed K] (h : Terminal g l u L) : False := by
  obtain ⟨f,q,a,J,hj,hu⟩ := h.normalize
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 11)
  obtain ⟨d,F,G,_,hf,hg,hm,hl,hs⟩ := hj.normalized A
  obtain ⟨V,hv⟩ := hm.root
  have hn := detect hv hm hl hs
  have he := (hv.quotient.lower (by decide : 10 ≤ 22)).map A.subtype
  rw [Polynomial.map_mul,hg,hf,mul_comm] at he
  have ht : Agree 10 (Good.dilate d q) (Good.dilate d f*(C a*Good.dilate d u)) := by
    have hh : Agree 10 (Good.dilate d q) (Good.dilate d (f*(C a*u))) := Good.agree_stretch hu d
    rwa [map_mul,map_mul,Good.dilate_C] at hh
  have hh := he.trans ht
  have hn' : (Good.dilate d f).eval 0 ≠ 0 := by
    rw [← hf,← coeff_zero_eq_eval_zero,coeff_map,hm.left,map_one]; exact one_ne_zero
  rw [Agree,← mul_sub,xpow_cancel hn'] at hh
  have h₁ := test_agree (u := V.map A.subtype) (v := C a*Good.dilate d u) hh
  rw [test_map,test_scale,h.vanish,mul_zero] at h₁
  exact hn ((map_eq_zero_iff _ A.subtype_injective).mp h₁)

end J2.TwoFiftyFive.Nine
