module

public import J2.Orbit363.Central

/-! # The four bottom coefficients determine the normalized Jacobian -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


namespace Bands
variable [CharZero K] (p : Bands S F G H D r J h k)
include p


set_option maxHeartbeats 900000 in
theorem bottom :
    r = 3*k^2-3*S.coeff 3*h^2-12*h^3 ∧ S.coeff 4*(2*r+3*h^3) = 0 ∧
    (S.coeff 3+3*h)*r = 3*h^4 ∧ J = r^3*(-6*r-24*h^3) := by
  obtain ⟨g₃,g₂,g₁,g₀,h₂,h₁,h₀⟩ := p.leading
  obtain ⟨cs,ds,es,tf,hz⟩ := p.central
  have u₂ := p.upper_at 2
  have u₁ := p.upper_at 1
  have u₀ := p.upper_at 0
  have l₁ := p.lower_at 1
  norm_num [coeff_product,Finset.sum_range_succ,p.second,p.third,g₂,g₁,g₀,h₂,h₁,h₀,
    cs,ds,es,tf] at u₂ u₁ u₀ l₁
  have hr : r = 3*k^2-3*S.coeff 3*h^2-12*h^3 := by linear_combination u₂-3*S.coeff 4*hz
  refine ⟨hr,?_,?_,?_⟩
  · linear_combination 2*u₁-(12*S.coeff 3+27*h)*hz
  · linear_combination u₀+6*(S.coeff 4*h+k)*hz
  have hd : 3*D.coeff 1 = 2*r+3*h^3 := by linear_combination -3*l₁-2*hr
  rw [p.value g₃ h₂]
  linear_combination -8*r^3*hd

theorem obstruction (hh : h = 0) (hk : k = 0) : False :=
  p.rn (by rw [p.bottom.1,hh,hk]; ring)

theorem law (hh : h ≠ 0) :
    15*(r*h)^3+J = 0 ∨ 468*(r*h)^6+30*(r*h)^3*J+J^2 = 0 := by
  obtain ⟨hr,ha,hb,hj⟩ := p.bottom
  obtain h₀|ht := mul_eq_zero.mp ha
  · right
    have hz := (mul_eq_zero.mp p.central.2.2.2.2).resolve_left hh
    rw [h₀] at hz
    have hk : k = 0 := by linear_combination hz/2
    rw [hk] at hr
    have hw : r^2+3*h^3*r+9*h^6 = 0 := by linear_combination r*hr-3*h^2*hb
    rw [hj]
    linear_combination 36*r^6*hw
  left
  rw [hj]
  linear_combination -3*r^3*ht

end Bands

end J2.Orbit363
