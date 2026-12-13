module

public import J2.Eightfold.AngleRows

/-! # The two terminal labels and their scale-independent invariant -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Angle
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K}
  {a b t d e u L v q l : K}

theorem System.nonzero (h : System a b t d e u L) (hn : L ≠ 0) : t ≠ 0 ∧ d ≠ 0 := by
  have ht : t ≠ 0 := by
    rintro rfl
    obtain ⟨h₁,h₂,_,h₄,h₅⟩ := h
    simp only [zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_add,add_zero] at h₁ h₂ h₄ h₅
    have hd : d ≠ 0 := by intro hz; simp [hz,hn] at h₅
    have h₃ : a*d = 2*e := by
      apply mul_left_cancel₀ hd
      linear_combination h₁/3
    apply pow_ne_zero 3 hd
    linear_combination h₄/4-b*h₂/4 + a*b*d*h₃/4
  refine ⟨ht,?_⟩
  rintro rfl
  have hh := h.nine
  simp [ht] at hh

structure Normal (a b t q : K) : Prop where
  nine : 3*a+6*q+t = 0
  ten : a^2+2*a*q+a*t+2*b-2*t-2*q^2 = 0
  eleven : 2*a^2*t+7*a*b-6*a*t-6*a*q^2+2*b*q+4*b*t+11*t+11*q*t = 0
  twelve : 3*a*b*t+4*a*t+7*a*q*t+2*b^2-2*b*t-2*b*q^2-4*t-6*q*t = 0

omit [CharZero K] in
theorem normalize (h : System (l*a) (l^2*b) (l^3*t) (-(l^4)*t) (l^5*t*q) u L)
    (hl : l ≠ 0) (ht : t ≠ 0) : Normal a b t q ∧
    L = -9*u^5*l^13*t^3*(b+q)*(b+1+2*q) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 9 hl) (pow_ne_zero 2 ht))
    linear_combination h₁
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 10 hl) (pow_ne_zero 2 ht))
    linear_combination h₂
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 11 hl) (pow_ne_zero 2 ht))
    linear_combination h₃
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 hl) (pow_ne_zero 2 ht))
    linear_combination h₄
  linear_combination h₅

theorem Normal.labels (h : Normal a b t q) (ht : t ≠ 0) :
    t = 4 ∧ 9*q^2+51*q+79 = 0 ∧ b = -3*q-3 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have ha : a = -2*q-t/3 := by linear_combination h₁/3
  subst a
  have hb : b = (9*q^2+6*q*t+t^2+9*t)/9 := by linear_combination h₂/2
  subst b
  have he : t = 4 := by
    apply mul_left_cancel₀ ht
    linear_combination h₄+(42*q+7*t)*h₃/33
  subst t
  have hq : 9*q^2+51*q+79 = 0 := by linear_combination 27*h₃/44
  refine ⟨rfl,hq,?_⟩
  linear_combination hq/9

/-- The two choices of terminal angle give the two roots of this quadratic.
All changes of the local parameter have dropped out. -/
def Law (L u v : K) : Prop :=
  ∃ k : K, k^2-20*k+343 = 0 ∧ 256*L^3 = 13^3*k*u^2*v^13

theorem law_of_normal (h : Normal a b t q) (ht : t ≠ 0)
    (he : L = -9*u^5*l^13*t^3*(b+q)*(b+1+2*q)) : Law L u (u*(l^3*t)) := by
  obtain ⟨rfl,hq,rfl⟩ := h.labels ht
  let η := 3*q+8
  have hη : η^2+η+7 = 0 := by unfold η; linear_combination hq
  have hη' : η^3 = 7-6*η := by linear_combination (η-1)*hη
  have hl : L = 13*η*u^5*l^13*4^3 := by
    unfold η
    linear_combination he-128*u^5*l^13*hq
  refine ⟨7-6*η,?_,?_⟩
  · linear_combination 36*hη
  rw [hl,← hη']
  ring

theorem System.law (h : System a b t d e u L) (hn : L ≠ 0) : Law L u (u*t) := by
  obtain ⟨ht,hd⟩ := h.nonzero hn
  obtain ⟨l,hl⟩ : ∃ l : K, d = -l*t :=
    ⟨-(d/t),by rw [neg_neg,div_mul_cancel₀ _ ht]⟩
  have hn' : l ≠ 0 := by intro hz; simp [hz,hd] at hl
  subst d
  obtain ⟨a,rfl⟩ : _ ∣ a := (isUnit_iff_ne_zero.mpr hn').dvd
  obtain ⟨b,rfl⟩ : _ ∣ b := (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hn')).dvd
  obtain ⟨t,rfl⟩ : _ ∣ t := (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hn')).dvd
  have ht' := right_ne_zero_of_mul ht
  obtain ⟨q,rfl⟩ : _ ∣ e := (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 5 hn') ht')).dvd
  rw [show -l*(l^3*t) = -(l^4)*t by ring] at h
  obtain ⟨hnorm,he⟩ := normalize h hn' ht'
  exact law_of_normal hnorm ht' he

theorem law (h : EndForm 2 3 8 3 A B u L) (hu : u ≠ 0) (hn : L ≠ 0)
    (hd : R.degree < 16) (hv : R.coeff 15 = v*A.coeff 16) (hh : A ∣ B-R) :
    Law L u v := by
  obtain ⟨a,b,t,d,e,ha⟩ := representation h hu
  obtain ⟨rfl,hs⟩ := value h hu ha hd hv hh
  exact hs.law hn

theorem Law.nonzero (h : Law L u v) (hn : L ≠ 0) : v ≠ 0 := by
  obtain ⟨k,_,he⟩ := h
  rintro rfl
  simp [hn] at he

def Opposite (u w : K) : Prop :=
  (u^2+w^2)*(343*(u^2-w^2)^2+400*u^2*w^2) = 0

omit [CharZero K] in
theorem Opposite.scale {z w : K} (h : Opposite (z*u) (z*w)) (hz : z ≠ 0) :
    Opposite u w := by
  unfold Opposite at *
  apply mul_left_cancel₀ (pow_ne_zero 6 hz)
  linear_combination h

theorem Law.opposite {w : K} (h : Law L u v) (hn : L ≠ 0) (h' : Law L w (-v)) :
    Opposite u w := by
  have hv := h.nonzero hn
  obtain ⟨j,hj,he⟩ := h
  obtain ⟨k,hk,he'⟩ := h'
  have hs : j*u^2+k*w^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 (by norm_num : (13:K) ≠ 0)) (pow_ne_zero 13 hv))
    linear_combination he'-he
  unfold Opposite
  rcases eq_or_ne j k with rfl|hne
  · have hj' : j ≠ 0 := by rintro rfl; norm_num at hj
    apply mul_eq_zero_of_left
    apply mul_left_cancel₀ hj'
    linear_combination hs
  apply mul_eq_zero_of_right
  have h₁ : j+k = 20 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hj-hk
  have h₂ : j*k = 343 := by linear_combination j*h₁-hj
  have h₃ : j*(u^2-w^2) = -20*w^2 := by linear_combination hs-w^2*h₁
  have h₄ : k*(u^2-w^2) = 20*u^2 := by linear_combination u^2*h₁-hs
  linear_combination k*(u^2-w^2)*h₃-20*w^2*h₄-(u^2-w^2)^2*h₂

end J2.Eightfold.Angle
