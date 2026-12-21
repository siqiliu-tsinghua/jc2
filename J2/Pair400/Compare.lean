module

public import J2.Pair400.Resolution
public import J2.Pair400.Unique
public import J2.Pair400.Response

/-! # 将两端的展开代入第二修正的标量式 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {T B : K[X]}

structure Prefix (a b : K) (F H k l B : K[X]) : Prop where
  first : Agree 10 F (3*k^2*B)
  second : Agree 10 H (3*k*B^2+3*C (a*b)*X*k^2*l)

def slope (a b : K) := a*b+7/5*a^2

theorem Prefix.variance (hp : Prefix a b F H k l B)
    (hk : Jet 1 3 31 f k) (hl : Agree 31 k l) :
    Agree 10 (6*f*moved a f H-2*F^2) (18*C (slope a b)*X*(k^3)^2) := by
  have hf := hk.congr.symm.lower (by decide : 10 ≤ 31)
  rw [pow_one] at hf
  have hH : Agree 10 H (3*k*B^2+3*C (a*b)*X*k^2*k) :=
    hp.second.trans ((Agree.refl _).add ((Agree.refl _).mul (hl.symm.lower (by decide))))
  have hh := ((Agree.refl (6:K[X])).mul hf).mul
    (hH.add ((Agree.refl (3*shift a)).mul hf))
  apply (hh.sub ((Agree.refl (2:K[X])).mul (hp.first.pow 2))).trans
  rw [slope,map_add,shift]
  convert Agree.refl _ using 1
  ring

variable [CharZero K]

theorem Prefix.signal (hp : Prefix a b F H k l B) (hk : Jet 1 3 31 f k)
    (hr : Resolved f F (moved a f H) u T) : Agree 10 (tilt 1 u k) B := by
  have hh := ((hr.tilted hk).symm.lower (by decide : 10 ≤ 31)).trans hp.first
  rw [Agree,← mul_sub] at hh
  exact (xpow_cancel (by norm_num [hk.value])).mp hh

theorem Resolved.balanced (h : Resolved f F H u T) (hk : Jet 1 3 31 f k)
    (hp : Agree 10 (6*f*H-2*F^2) (18*C d*X*(k^3)^2)) :
    Balanced k u 1 (-50*d) T := by
  have hw : Agree 31 (k^3) f := by simpa using hk.congr
  have hv : Agree 31
      ((↑(3:ℕ):K[X])*k^3*operator 3 5 0 (k^3) T +
        X^21*centered 3 0 (horizontal u) (verticalPart u) (k^3))
      ((↑(3:ℕ):K[X])*f*operator 3 5 0 f T +
        X^21*centered 3 0 (horizontal u) (verticalPart u) f) := by
    simp only [TwoTwenty.operator,centered,flow,action]
    repeat' first | exact hw | exact Agree.refl _ | apply Agree.sub |
      apply Agree.add | apply Agree.radial | apply Agree.pow | apply Agree.mul
  rw [h.variance,variance_root 2] at hv
  have hd : Agree 31 (25*X^21*(6*f*H-2*F^2)) (25*X^21*(18*C d*X*(k^3)^2)) := by
    obtain ⟨p,he⟩ := hp
    exact ⟨25*p,by rw [← mul_sub,he]; ring⟩
  have hh := hv.trans hd
  refine ⟨h.deg,(xpow_cancel (f := ((2:K[X])+1)^2*(k^2)^2*k) (by norm_num [hk.value])).mp ?_⟩
  convert (show X^31 ∣ _ from hh) using 1
  simp only [response,map_one,map_mul,map_neg,map_ofNat]
  push_cast
  ring
theorem Resolved.injective (h : Resolved f F H u T) (h' : Resolved f G I u T) :
    F = G ∧ H = I := by
  have he := h.first.trans h'.first.symm
  subst G
  refine ⟨rfl,?_⟩
  have hm : (5:K[X])*X^21 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ X_ne_zero)
  have hh := mul_left_cancel₀ hm (h.second.trans h'.second.symm)
  unfold remainder at hh
  exact mul_left_cancel₀ (by norm_num : (10:K[X]) ≠ 0)
    (sub_left_inj.mp (sub_left_inj.mp hh))

theorem scale_eq (hs : slope a b = slope b a) (he : a^7 = b^7) : a = b := by
  unfold slope at hs
  have h₂ : a^2 = b^2 := by linear_combination 5*hs/7
  have h₆ : a^6 = b^6 := by rw [show 6 = 2*3 by rfl,pow_mul,pow_mul,h₂]
  by_cases hb : b = 0
  · subst b
    simpa using eq_zero_of_pow_eq_zero (show a^2 = 0 by simpa using h₂)
  rw [pow_succ a 6,pow_succ b 6,h₆] at he
  exact mul_left_cancel₀ (pow_ne_zero 6 hb) he

theorem compare [IsAlgClosed K] {f' g' F' G' H' I' : K[X]} {J' : K}
    (h : Angle a J f g F G H I) (h' : Angle b J' f' g' F' G' H' I')
    (hj : a^7*J = b^7*J') (hk : Jet 1 3 31 f k) (hl : Jet 1 3 31 f' l)
    (hp : Prefix a b F H k l B) (hq : Prefix b a F' H' l k B) :
    a = b ∧ f = f' ∧ F = F' ∧ H = H' := by
  obtain ⟨u,T,hu⟩ := h.resolve
  obtain ⟨v,Z,hv⟩ := h'.resolve
  have he := (hp.signal hk hu).trans (hq.signal hl hv).symm
  have hr : Root k := ⟨_,_,_,h.pure,hk⟩
  have hs : Root l := ⟨_,_,_,h'.pure,hl⟩
  have hw := (hr.rigid hs he).1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := same h.pure h'.pure hk hl he
  have h₁ := hu.balanced hk (hp.variance hk hw)
  have h₂ := hv.balanced hk ((hq.variance hl hw.symm).trans
    ((Agree.refl _).mul (((hw.symm.lower (by decide : 10 ≤ 31)).pow 3).pow 2)))
  obtain ⟨hd,rfl⟩ := h₁.unique h₂ hr
  have ha := scale_eq (mul_left_cancel₀ (by norm_num : (-50:K) ≠ 0) hd)
    (mul_right_cancel₀ h.pure.jn hj)
  subst b
  obtain ⟨hf,hH⟩ := hu.injective hv
  exact ⟨rfl,rfl,hf,add_right_cancel hH⟩

end J2.Pair400
