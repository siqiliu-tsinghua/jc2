module

public import J2.IntegralThree.Fifth
public import J2.IntegralAxis.Cases

/-! # Resolving the resonances at indices four and five over the original field -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K]
    {f g φ A B F G H I M N T : Polynomial K} {j h s u v w a b c d : K}

theorem diagonal (r : Reduced 3 s u 0 b c f g φ) : b = -2*s^3 ∧ s ≠ 0 := by
  obtain ⟨i,hi,hj,hn⟩ := r.toRoot.tail (by decide) (by norm_num)
  have hb : b = -2*s^3 := by
    by_cases h₄ : φ.coeff 4 = 0
    · have hs : Silent 3 5 φ := by
        intro n hn h
        rwa [show n = 4 by omega]
      have he := hs.equation r (by decide : 3 < 5) le_rfl (by decide)
      have h₅ : φ.coeff 5 ≠ 0 := by
        interval_cases i
        · contradiction
        exact hn
      norm_num at he
      linear_combination he.resolve_right h₅
    have hs : Silent 3 4 φ := by intro n hn h; omega
    have he := hs.equation r (by decide : 3 < 4) le_rfl (by decide)
    norm_num at he
    linear_combination he.resolve_right h₄
  refine ⟨hb,?_⟩
  rintro rfl
  simp at hb
  subst b
  have h₁ := r.step (by decide : 0 < 2*3)
  have h₃ := r.step (by decide : 2 < 2*3)
  norm_num [cubeFlow,spin_coeff,r.base,r.center] at h₁ h₃
  subst c
  have hu : u ≠ 0 := by simpa using r.nonzero
  exact (pow_ne_zero 3 hu) (by linear_combination h₃/6)

set_option maxHeartbeats 900000 in
theorem unit (r : Reduced 3 1 u 0 (-2) c f g φ) (hj : Jet 4 3 20 f g) :
    u = 0 ∧ φ.coeff 2 = 0 ∧ φ.coeff 3 = 0 := by
  have h₁ := r.step (by decide : 0 < 2*3)
  have h₂ := r.step (by decide : 1 < 2*3)
  have h₃ := r.step (by decide : 2 < 2*3)
  have h₅ := r.step (by decide : 4 < 2*3)
  have h₆ := r.step (by decide : 5 < 2*3)
  norm_num [cubeFlow,spin_coeff,r.base,r.center] at h₁ h₂ h₃ h₅ h₆
  have hc : c = 10*u := by linear_combination -h₁/3
  subst c
  have h2 : φ.coeff 2 = 3*u^2 := by linear_combination -h₂/12
  rw [h2] at h₃
  have h3 : φ.coeff 3 = -8*u^3 := by linear_combination -h₃/6
  have h4 : φ.coeff 4 ≠ 0 := by
    intro h
    have h6 : φ.coeff 6 = 0 := by rw [h] at h₆; linear_combination -h₆/12
    have hv := no_fifth r.toRoot hj h2 h3 h h6
    obtain ⟨i,hi,hj,hn⟩ := r.toRoot.tail (by decide) (by norm_num)
    interval_cases i <;> contradiction
  have hu : u = 0 := by
    apply mul_right_cancel₀ h4
    linear_combination h₅/12
  simp [hu] at h2 h3
  exact ⟨hu,h2,h3⟩

theorem simple (r : Reduced 3 s u 0 b c f g φ) (hj : Jet 4 3 20 f g) :
    u = 0 ∧ φ.coeff 2 = 0 ∧ φ.coeff 3 = 0 := by
  obtain ⟨rfl,hs⟩ := diagonal r
  have hr := r.scale (inv_ne_zero hs)
  rw [mul_inv_cancel₀ hs,zero_mul,mul_assoc,← mul_pow,mul_inv_cancel₀ hs,one_pow,mul_one] at hr
  obtain ⟨hu,h₂,h₃⟩ := unit hr hj
  exact ⟨(mul_eq_zero.mp hu).resolve_right (inv_ne_zero hs),h₂,h₃⟩

end J2.IntegralThree
