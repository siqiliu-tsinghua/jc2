module

public import J2.Five357.Reverse
public import J2.Approx.Nonzero

/-! # Removing the three additive freedoms in the two outputs -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {η u v ν J : K}

structure Trim (P Q : Plane K) (η u v ν J : K) : Prop extends Raw P Q η u v ν J where
  plain : entry P 7 0 = 0
  square : entry Q 3 0 = 0
  linear : entry Q 10 0 = 0

theorem Raw.normalize (h : Raw P Q η u v ν J) : ∃ U V, Trim U V η u v ν J := by
  let a := entry Q 3 0/(entry P 0 0)^2
  let T := Q-C a*(x K^3*P^2)
  let b := entry T 10 0/entry P 0 0
  let c := entry P 7 0
  have h₀ : entry (P^2) 0 0 = (entry P 0 0)^2 := by
    rw [pow_two,entry_mul,pow_two]
    simp
  have h₁ : localJac 7 17 P (x K^3*P^2) = 0 := by
    have hh := localJac_pow 7 7 P P 2
    rw [show localJac 7 7 P P = 0 by unfold localJac; ring,mul_zero] at hh
    have hp := localJac_pad (show (14:ℤ) ≤ 17 by decide) 7 P (P^2)
    rw [show localJac 7 14 P (P^2) = 0 from hh,mul_zero] at hp
    exact hp
  have h₂ : localJac 7 17 P (x K^10*P) = 0 := by
    have hp := localJac_pad (show (7:ℤ) ≤ 17 by decide) 7 P P
    rw [show localJac 7 7 P P = 0 by unfold localJac; ring,mul_zero] at hp
    exact hp
  have h₃ (R : Plane K) : localJac 17 7 R (x K^7) = 0 := by
    have hx : radial 7 (x K^7) = 0 := by
      rw [radial,scaled_diff_pow,pderiv_X_self,mul_one]
      norm_num
    rw [localJac,hx,pderiv_pow,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
    ring
  refine ⟨P-C c*x K^7,T-C b*(x K^10*P),
    ⟨⟨h.first.sub ?_,(h.second.sub ?_).sub ?_,?_,?_,h.unit,h.nz,?_,?_,?_⟩,?_,?_,?_⟩⟩
  · exact (((bound_x _ _).pow 7).C_mul c).mono (by decide)
  · exact ((((bound_x _ _).pow 3).mul (h.first.pow 2)).C_mul a).mono (by decide)
  · exact ((((bound_x _ _).pow 10).mul h.first).C_mul b).mono (by decide)
  · simpa [entry_sub,entry_scale,entry_x] using h.left
  · unfold T
    rw [entry_sub,entry_scale,entry_x_pow_mul (by decide : 0 < 10),mul_zero,sub_zero,
      entry_sub,entry_scale,entry_x_pow_mul (by decide : 0 < 3),mul_zero,sub_zero]
    exact h.right
  · simp [entry_sub,entry_scale,entry_x,h.low]
  · simp [entry_sub,entry_scale,entry_x,h.link]
  · unfold T
    rw [localJac_swap,localJac_sub,localJac_C_mul,h₃,mul_zero,sub_zero,localJac_swap,neg_neg,
      localJac_sub,localJac_C_mul,h₂,mul_zero,sub_zero,localJac_sub,localJac_C_mul,
      h₁,mul_zero,sub_zero,h.equation]
  · simp [entry_sub,entry_scale,entry_x,c]
  · rw [entry_sub,entry_scale,entry_x_pow_mul (by decide : 3 < 10),mul_zero,sub_zero]
    unfold T a
    rw [entry_sub,entry_scale,entry_pad (P^2) 0 0 3,h₀,div_mul_cancel₀ _ (pow_ne_zero _ h.left),sub_self]
  · unfold b
    rw [entry_sub,entry_scale,entry_pad P 0 0 10,div_mul_cancel₀ _ h.left,sub_self]

end J2.Five357
