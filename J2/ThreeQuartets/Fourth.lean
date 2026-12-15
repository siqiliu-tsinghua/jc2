module

public import J2.Poles.TriplePair

/-! # Cancellation of the two traces at three equally spaced centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeQuartets
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {J v w u t p q r x y E A B D a b : K}

def Fourth (E A : K) : Prop := 192*A^2+240*E*A+25*E^2 = 0

omit [CharZero K] in
theorem fourth (h : TwinLaw J v w) (hj : J ≠ 0) : Fourth (J*v^3) (w^2) := by
  obtain ⟨u,_,ht,he⟩ := h
  have hp : 16*w^2*(u^2*v^5) = J^2*v^3 := by
    linear_combination v^3*(4*u*v*w-J)*he
  unfold TripleLaw at ht
  unfold Fourth
  apply mul_left_cancel₀ (pow_ne_zero 2 hj)
  linear_combination 64*w^4*ht-(240*J*w^2+25*(16*w^2*(u^2*v^5)+J^2*v^3))*hp

/-- With contributions v,v,-2v the squared fourth traces must be
two roots of the same quadratic and one root with scale -8.
Their signed square roots cannot sum to zero. -/
theorem obstruct (he : E ≠ 0) (ha : Fourth E A) (hb : Fourth E B) (hd : Fourth (-8*E) D)
    (hs : (D-A-B)^2 = 4*A*B) : False := by
  unfold Fourth at ha hb hd
  by_cases h : A = B
  · subst B
    have h' : D*(D-4*A) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp h' with rfl|h₄
    · exact (mul_ne_zero (by norm_num : (1600:K) ≠ 0) (pow_ne_zero 2 he))
        (by linear_combination hd)
    rw [sub_eq_zero.mp h₄] at hd
    have hp : 48*A = 5*E := by
      apply mul_left_cancel₀ he
      linear_combination (16*ha-hd)/240
    exact (mul_ne_zero (by norm_num : (120000:K) ≠ 0) (pow_ne_zero 2 he)) (by
      linear_combination 2304*ha-(9216*A+12480*E)*hp)
  have hu : 192*(A+B)+240*E = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination ha-hb
  have hw : 192*A*B = 25*E^2 := by linear_combination A*hu-ha
  have hg : 48*D^2+120*E*D+50*E^2 = 0 := by
    linear_combination 48*hs + hw + (2*D-A-B+5*E/4)/4*hu
  have hp : 12*D = 7*E := by
    apply mul_left_cancel₀ he
    linear_combination (4*hg-hd)/200
  exact (mul_ne_zero (by norm_num : (19632:K) ≠ 0) (pow_ne_zero 2 he)) (by
    linear_combination 144*hg-(576*D+1776*E)*hp)

theorem equal (hj : J ≠ 0) (h₁ : TwinLaw J v p) (h₂ : TwinLaw J v q)
    (h₃ : TwinLaw J (-2*v) r) (hw : p+q+r = 0) : False := by
  apply obstruct (mul_ne_zero hj (pow_ne_zero 3 (h₁.ne hj))) (fourth h₁ hj) (fourth h₂ hj)
    (D := r^2)
  · rw [show -8*(J*v^3) = J*(-2*v)^3 by ring]
    exact fourth h₃ hj
  rw [show r = -(p+q) by linear_combination hw]
  ring

theorem cancel (hj : J ≠ 0) (h₀ : TwinLaw J v p) (h₁ : u = 0 ∨ TwinLaw J u q)
    (h₂ : w = 0 ∨ TwinLaw J w r) (ha : a ≠ 0) (hb : b ≠ 0)
    (hap : a+b = 0 ∨ a = 2*b ∨ b = 2*a)
    (hs : v+u+w = 0) (ht : a*u+b*w = 0) (hw : p+q+r = 0) : False := by
  have hn := h₀.ne hj
  rcases h₁ with rfl|h₁
  · have := (mul_eq_zero.mp (show b*w = 0 by simpa using ht)).resolve_left hb
    simp [this,hn] at hs
  rcases h₂ with rfl|h₂
  · have := (mul_eq_zero.mp (show a*u = 0 by simpa using ht)).resolve_left ha
    simp [this,hn] at hs
  rcases hap with h|h|h
  · have he : w = u := by
      apply mul_left_cancel₀ hb
      linear_combination ht-u*h
    subst w
    rw [show v = -2*u by linear_combination hs] at h₀
    exact equal hj h₁ h₂ h₀ (by linear_combination hw)
  · subst a
    have he : w = -2*u := by
      apply mul_left_cancel₀ hb
      linear_combination ht
    subst w
    rw [show v = u by linear_combination hs] at h₀
    exact equal hj h₀ h₁ h₂ hw
  subst b
  have he : u = -2*w := by
    apply mul_left_cancel₀ ha
    linear_combination ht
  subst u
  rw [show v = w by linear_combination hs] at h₀
  exact equal hj h₀ h₂ h₁ (by linear_combination hw)

end J2.ThreeQuartets
