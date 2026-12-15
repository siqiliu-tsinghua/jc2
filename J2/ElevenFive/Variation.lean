module

public import J2.GD.Positive.Theta
public import J2.GD.Reflection

/-! # The determinant of a variation and the first polynomial vector field -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}

structure Angle (A B : K[X]) (κ : K) : Prop where
  da : A.natDegree = 12
  db : B.natDegree = 20
  za : X ∣ A
  zb : X^2 ∣ B
  ne : κ ≠ 0
  eqn : 5*derivative A*B-3*A*derivative B = C κ*X^2

def Variation (m : ℕ) (A B p q : K[X]) :=
  ((m:K[X])-5)*p*derivative B-5*derivative p*B+
    3*A*derivative q-((m:K[X])-3)*derivative A*q = 0

def Second (A B p q S T : K[X]) :=
  S*derivative B-5*derivative S*B+3*A*derivative T-3*derivative A*T+
    2*p*derivative q-4*derivative p*q = 0

theorem Angle.parameter (h : Angle A B κ)
    (hd : X^i ∣ 5*B*p-3*A*q) (he : Variation m A B p q) :
    ∃ N : K[X], X^i ∣ N ∧ 5*B*p-3*A*q = C κ*N ∧
      theta m 3 A N = (m:K[X])*(X^3*p) := by
  let D := 5*B*p-3*A*q
  let N := C κ⁻¹*D
  have hn : D = C κ*N := by
    rw [show N = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ h.ne,map_one,one_mul]
  refine ⟨N,dvd_mul_of_dvd_right hd _,hn,?_⟩
  unfold Variation at he
  have hd' := congrArg derivative hn
  simp only [D,map_sub,derivative_mul,derivative_ofNat,derivative_C] at hd'
  unfold D at hn
  rw [theta_eq]
  push_cast
  apply mul_left_cancel₀ (C_ne_zero.mpr h.ne)
  linear_combination -((m:K[X])*X*derivative A)*hn + 3*X*A*hd'
    + ((m:K[X])*X*p)*h.eqn + 3*X*A*he

theorem Angle.first [CharZero K] (h : Angle A B κ) (hp : X ∣ p) (hq : X^2 ∣ q)
    (he : Variation 7 A B p q) :
    ∃ U V : K[X], X ∣ U ∧ 7*X*V = X*derivative U+2*U ∧
      p = U*derivative A-3*V*A ∧ q = U*derivative B-5*V*B := by
  have hd : X^3 ∣ 5*B*p-3*A*q := by
    apply dvd_sub
    · rw [pow_succ]
      exact mul_dvd_mul (dvd_mul_of_dvd_right h.zb _) hp
    rw [pow_succ']
    exact mul_dvd_mul (dvd_mul_of_dvd_right h.za _) hq
  obtain ⟨_,⟨R,rfl⟩,hn,ht⟩ := h.parameter hd he
  let U := X*R
  have hu : X^3*R = X^2*U := by rw [show U = _ from rfl]; ring
  rw [hu] at hn ht
  have hx : X ∣ U := dvd_mul_right _ _
  have hv : X ∣ X*derivative U+2*U := dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hx _)
  obtain ⟨W,hw⟩ := hv
  let V := C (7:K)⁻¹*W
  have hb : 7*X*V = X*derivative U+2*U := by
    rw [hw,show V = _ from rfl]
    rw [show (7:K[X])*X*(C (7:K)⁻¹*W) = C (7*(7:K)⁻¹)*(X*W) by
      rw [map_mul,map_ofNat]; ring, mul_inv_cancel₀ (by norm_num),map_one,one_mul]
  rw [theta_eq,derivative_mul,derivative_pow,derivative_X] at ht
  norm_num [map_ofNat] at ht
  have ha : p = U*derivative A-3*V*A := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (7:K[X]) ≠ 0) (pow_ne_zero 3 X_ne_zero))
    linear_combination -ht + 3*A*X^2*hb
  refine ⟨U,V,hx,hb,ha,?_⟩
  rw [ha] at hn
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (3:K[X]) ≠ 0)
    (ne_zero_of_natDegree_gt (by rw [h.da]; decide : 0 < A.natDegree) : A ≠ 0))
  linear_combination -hn+U*h.eqn

theorem Second.remainder (h : Second A B p q S T) (he : Variation 7 A B p q)
    (hp : p = U*derivative A-3*V*A) (hq : q = U*derivative B-5*V*B) :
    Variation 6 A B (2*S-(U*derivative p-2*V*p)) (2*T-(U*derivative q-4*V*q)) := by
  unfold Second at h
  unfold Variation at he ⊢
  norm_num at he ⊢
  have hh := congrArg derivative he
  have h₁ := congrArg derivative hp
  have h₂ := congrArg derivative hq
  simp only [map_add,map_sub,derivative_mul,derivative_ofNat,derivative_zero] at hh h₁ h₂ ⊢
  linear_combination 2*h-U*hh-(derivative U-6*V)*he-2*p*h₂+4*q*h₁-
    2*derivative q*hp+4*derivative p*hq

theorem Angle.second [CharZero K] (h : Angle A B κ) (h₂ : Second A B p q S T)
    (he : Variation 7 A B p q) (hU : X ∣ U) (hq₀ : X^2 ∣ q) (ht : X ∣ T)
    (hp : p = U*derivative A-3*V*A) (hq : q = U*derivative B-5*V*B) :
    ∃ W : K[X], X*(2*S-(U*derivative p-2*V*p)) =
        2*X*derivative A*W-A*(X*derivative W+2*W) := by
  have hu : X^2 ∣ 5*B*(2*S-(U*derivative p-2*V*p))-3*A*(2*T-(U*derivative q-4*V*q)) := by
    apply dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h.zb _) _)
    rw [sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_right h.za _) (dvd_sub (dvd_mul_of_dvd_right ht _)
      (dvd_sub (dvd_mul_of_dvd_left hU _) (dvd_mul_of_dvd_right
        ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq₀) _)))
  obtain ⟨_,⟨W,rfl⟩,_,hw⟩ := h.parameter hu (h₂.remainder he hp hq)
  rw [theta_eq,derivative_mul,derivative_pow,derivative_X] at hw
  norm_num [map_ofNat] at hw
  refine ⟨C (1/2:K)*W,?_⟩
  rw [derivative_C_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X:K[X]) ≠ 0))
  have hc : 2*C (1/2:K) = (1:K[X]) := by
    rw [← map_ofNat C (n := 2),← map_mul,show (2:K)*(1/2) = 1 by norm_num,map_one]
  apply mul_left_cancel₀ (show (6:K[X]) ≠ 0 by norm_num)
  linear_combination -hw-3*X^2*(2*X*derivative A*W-A*(X*derivative W+2*W))*hc

end J2.ElevenFive
