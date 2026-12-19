module

public import J2.Eightfold.AngleLaw

/-! # The oriented scale and label of an eightfold terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Angle

variable {K : Type*} [Field K] [CharZero K] {a b t d e u L : K}

theorem System.scale (h : System a b t d e u L) (hn : L ≠ 0) :
    ∃ l q : K, l ≠ 0 ∧ 9*q^2+51*q+79 = 0 ∧
      a = l*(-2*q-4/3) ∧ b = l^2*(-3*q-3) ∧ t = l^3*4 ∧
      d = -(l^4)*4 ∧ e = l^5*4*q ∧
      L = 13*(3*q+8)*u^5*l^13*4^3 := by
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
  obtain ⟨rfl,hq,rfl⟩ := hnorm.labels ht'
  have ha : a = -2*q-4/3 := by linear_combination hnorm.nine/3
  refine ⟨l,q,hn',hq,by rw [ha],rfl,rfl,by ring,rfl,?_⟩
  linear_combination he-128*u^5*l^13*hq

end J2.Eightfold.Angle
