module

public import J2.SevenPair.Variation

/-! # Eliminating the common odd coefficient without dividing by either variation -/

@[expose] public section
noncomputable section
namespace J2.SevenPair

variable {K : Type*} [Field K] {a b c l m r u v w L M S T U V X Y D E : K}
open Angle

/-- Equations in the two angles, the mother ratio and the relative scale. -/
def sameSource (X Y r u : K) := source X = r^8*u^11*source Y

def pole (X Y r u : K) := six X+r^2*u^3*six Y

def cubic (X Y r u : K) :=
  drift X^2*variation Y*((r-4)*amp X+2*r*u^2*amp Y) -
  drift Y^2*variation X*((4*r-1)*r*u^3*amp Y-2*r*u*amp X)

theorem same_source (ha : a ≠ 0) (hr : r ≠ 0) (hw : w ≠ 0) (hb : b = -r*a)
    (hs : source X = -(a⁻¹)^8*v^22*c) (ht : source Y = -(b⁻¹)^8*w^22*c) :
    sameSource X Y r ((v/w)^2) := by
  rw [sameSource,hs,ht,hb]
  field_simp

theorem total_pole (hv : v ≠ 0) (hw : w ≠ 0) (hb : b = -r*a) :
    b^2/w^6*six Y+a^2/v^6*six X = a^2/v^6*pole X Y r ((v/w)^2) := by
  rw [pole,hb]
  field_simp
  ring

theorem relative (ha : a ≠ 0) (hw : w ≠ 0) (hb : b = -r*a)
    (hl : a*l = 3*c*v^3) (hm : b*m = 3*c*w^3) :
    l^2 = r^2*((v/w)^2)^3*m^2 := by
  rw [hb] at hm
  have he : l = -r*(v/w)^3*m := by
    field_simp
    apply mul_left_cancel₀ ha
    linear_combination w^3*hl-v^3*hm
  rw [he]
  ring

theorem second_left (hL : L ≠ 0) (hM : M = -r*u^2*L)
    (hm : 2*(2*(L*S)-M*T) = L*(2*U-(r-8)*S)) :
    (r-4)*S+2*r*u^2*T = 2*U := by
  rw [hM] at hm
  apply mul_left_cancel₀ hL
  linear_combination hm

theorem second_right (hL : L ≠ 0) (hM : M = -r*u^2*L)
    (hr : r ≠ 0) (hm : 2*(L*S-2*(M*T)) = M*(2*V-(8-r⁻¹)*T)) :
    (4*r-1)*r*u^3*T-2*r*u*S = 2*r^2*u^3*V := by
  rw [hM] at hm
  have hi : r*r⁻¹ = 1 := mul_inv_cancel₀ hr
  apply mul_left_cancel₀ hL
  linear_combination -r*u*hm + r*u^3*L*T*hi

theorem compare_cubic (hL : L ≠ 0) (hM : M = -r*u^2*L) (hr : r ≠ 0)
    (h₁ : 2*(2*(L*amp X)-M*amp Y) = L*(2*l^2*variation X-(r-8)*amp X))
    (h₂ : 2*(L*amp X-2*(M*amp Y)) = M*(2*m^2*variation Y-(8-r⁻¹)*amp Y))
    (h₃ : (l*drift X)^2 = r^2*u^3*(m*drift Y)^2) :
    cubic X Y r u = 0 := by
  rw [mul_assoc 2 (l^2)] at h₁
  rw [mul_assoc 2 (m^2)] at h₂
  rw [cubic,second_left hL hM h₁,second_right hL hM hr h₂]
  linear_combination 2*variation X*variation Y*h₃

end J2.SevenPair
