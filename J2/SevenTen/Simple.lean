module

public import J2.SevenTen.Square

/-! # Extracting the first root power from the cube of the second quotient -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}
variable {ξ η δ τ a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {l μ : K}

namespace Expansion
variable (h : Expansion f g e b d w k ξ η δ τ)
  (s : Ratios f g e b d w a₀ a₁ a₂ b₀ b₁ b₂)
include h s

theorem simple0 : Agree 3 a₀ k := by
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  have ht := s.a0.symm.trans (((h.ratio0 s).lower (by decide)).pow _)
  refine finish ((right _ (h.base.symm.lower (by decide))).trans ht) ?_
  ring

variable [CharZero K]

theorem order1 : X^16 ∣ b₁ := by
  apply ((h.ratio1 s).lower (by decide : 16 ≤ 20)).dvd
  exact dvd_add (dvd_mul_of_dvd_right h.vξ _)
    (dvd_mul_of_dvd_left ((pow_dvd_pow X (by decide : 16 ≤ 17)).trans h.vδ) _)

theorem simple1 : Agree 19 a₁ (ξ+3*δ) := by
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  have h₁ := (gain ((h.ratio0 s).pow 2) (h.order1 s) (by decide : 19 ≤ 5+16)).trans
    (left _ ((h.ratio1 s).lower (by decide)))
  have he := (gain_left (h.simple0 s) h.ve (by decide : 19 ≤ 3+16)).trans
    (right _ (h.first.lower (by decide)))
  have hh := s.a1.symm
  rw [mul_assoc] at hh
  have ht := (hh.trans (left 3 h₁)).sub he
  rw [add_sub_cancel_right] at ht
  refine finish ((right _ (h.base.symm.lower (by decide))).trans ht) ?_
  ring

theorem simple2 (ht : X^34 ∣ τ) : Agree 34 (2*a₂) η := by
  have h₂ : Agree 34 (2*b₂) (2*k*η+2*ξ^2+2*δ*ξ) := by
    have hx : Agree 34 τ 0 := by rwa [Agree,sub_zero]
    have hh := ((h.ratio2 s).lower (by decide : 34 ≤ 36)).trans ((Agree.refl _).add hx)
    rwa [add_zero] at hh
  have h₂' : X^31 ∣ 2*b₂ := by
    apply (h₂.lower (by decide : 31 ≤ 34)).dvd
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right h.vη _)
      (dvd_mul_of_dvd_right (xpow_pow h.vξ (by decide)) _))
      (xpow_mul (dvd_mul_of_dvd_right h.vδ _) h.vξ (by decide))
  have h₁ : Agree 34 (b₁^2) ((2*k*ξ+δ*k)^2) := by
    have hz : X^16 ∣ 2*k*ξ+δ*k := ((h.ratio1 s).symm.lower (by decide : 16 ≤ 20)).dvd
      (h.order1 s)
    rw [pow_two,pow_two]
    exact (gain (h.ratio1 s) (h.order1 s) (by decide)).trans
      (gain_left (h.ratio1 s) hz (by decide))
  have hb := (gain ((h.ratio0 s).pow 2) h₂' (by decide : 34 ≤ 5+31)).trans (left _ h₂)
  have hc := (gain (h.ratio0 s) (xpow_pow (h.order1 s) (by decide : 32 ≤ 16*2))
    (by decide : 34 ≤ 5+32)).trans (left _ h₁)
  have he := (gain_left (h.simple1 s) h.ve (by decide : 34 ≤ 19+16)).trans
    (right _ (h.first.lower (by decide)))
  have hd := (gain_left (h.simple0 s) (dvd_mul_of_dvd_right h.vd (2:K[X]))
    (by decide : 34 ≤ 3+31)).trans (right _ (h.second.lower (by decide)))
  have hh := left 2 s.a2.symm
  rw [show 2*(3*b₀^2*b₂+3*b₀*b₁^2) = 3*(b₀^2*(2*b₂))+6*(b₀*b₁^2) by ring] at hh
  have hv := ((hh.trans ((left 3 hb).add (left 6 hc))).sub hd).sub (left 2 he)
  rw [show 2*(f*a₂+e*a₁+d*a₀)-2*d*a₀-2*(e*a₁) = f*(2*a₂) by ring] at hv
  have hz : Agree 34 (6*k^4*δ^2) 0 := by
    rw [Agree,sub_zero]
    exact dvd_mul_of_dvd_right (xpow_pow h.vδ (by decide)) _
  have hw := hv.sub hz.symm
  rw [sub_zero] at hw
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  refine finish ((right _ (h.base.symm.lower (by decide))).trans hw) ?_
  ring

end Expansion

end J2.SevenTen.Grid
