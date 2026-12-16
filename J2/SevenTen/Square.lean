module

public import J2.SevenTen.Correction

/-! # The three rows of the rational function representing the square -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Grid
open Polynomial GD

variable {K : Type*} [Field K] {f g e b d w H G k : K[X]} {J a r c : K} {i j t m n q : ℕ}
variable {ξ η δ τ a₀ a₁ a₂ b₀ b₁ b₂ : K[X]} {l μ : K}

theorem gain_left (h : Agree n f g) (hd : X^m ∣ k) (hq : q ≤ n+m) :
    Agree q (k*f) (k*g) := by
  rw [mul_comm k,mul_comm k]
  exact gain h hd hq

namespace Expansion
variable [CharZero K] (h : Expansion f g e b d w k ξ η δ τ)
include h

theorem partner1 : Agree 20 b (7*k^6*ξ+δ*k^6) := by
  refine cancel (p := 5*k^5) ?_ (by simp [h.k0])
  have he := h.first.lower (by decide : 20 ≤ 36)
  have hg := (gain h.partner h.ve (by decide : 20 ≤ 17+16)).trans (left _ he)
  have ht := h.small.add (left 7 hg)
  rw [det,mul_assoc (7:K[X]),sub_add_cancel] at ht
  refine finish ((right b (left 5 (h.base.symm.lower (by decide : 20 ≤ 36)))).trans ht) ?_
  ring

theorem partner2 :
    Agree 36 (2*w) (7*k^6*η+42*k^5*ξ^2+12*δ*k^5*ξ+τ*k^5) := by
  refine cancel (p := 5*k^5) ?_ (by simp [h.k0])
  have h₂ : X^31 ∣ 2*d := dvd_mul_of_dvd_right h.vd _
  have hg := (gain h.partner h₂ (by decide : 36 ≤ 17+31)).trans (left _ h.second)
  have he := (gain_left h.partner1 h.ve (by decide : 36 ≤ 20+16)).trans (right _ h.first)
  have ht := h.large.add (left 7 hg)
  rw [det,mul_assoc (7:K[X]),sub_add_cancel] at ht
  have ht' := ((right (2*w) (left 5 h.base.symm)).trans ht)
  rw [mul_assoc (2:K[X]) e b] at ht'
  refine finish (ht'.trans (((left 2 he).add (.refl _)).add (.refl _))) ?_
  ring

variable (s : Ratios f g e b d w a₀ a₁ a₂ b₀ b₁ b₂)
include s

omit [CharZero K] in
theorem ratio0 : Agree 5 b₀ (k^2) := by
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  refine finish (((right b₀ (h.base.symm.lower (by decide))).trans s.b0.symm).trans
    (h.partner.lower (by decide))) ?_
  ring

theorem ratio1 : Agree 20 b₁ (2*k*ξ+δ*k) := by
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  have he := (gain_left (h.ratio0 s) h.ve (by decide : 20 ≤ 5+16)).trans
    (right _ (h.first.lower (by decide)))
  have hb := (s.b1.symm.trans h.partner1).sub he
  rw [add_sub_cancel_right] at hb
  refine finish ((right _ (h.base.symm.lower (by decide))).trans hb) ?_
  ring

theorem ratio2 : Agree 36 (2*b₂) (2*k*η+2*ξ^2+2*δ*ξ+τ) := by
  refine cancel (p := k^5) ?_ (by simp [h.k0])
  have he := (gain_left (h.ratio1 s) h.ve (by decide : 36 ≤ 20+16)).trans
    (right _ h.first)
  have hd := (gain_left (h.ratio0 s) (dvd_mul_of_dvd_right h.vd (2:K[X]))
    (by decide : 36 ≤ 5+31)).trans (right _ h.second)
  have hb := (((left 2 s.b2.symm).trans h.partner2).sub hd).sub (left 2 he)
  rw [show 2*(f*b₂+e*b₁+d*b₀)-2*d*b₀-2*(e*b₁) = f*(2*b₂) by ring] at hb
  refine finish ((right _ h.base.symm).trans hb) ?_
  ring

end Expansion

end J2.SevenTen.Grid
