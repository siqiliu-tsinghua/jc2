module

public import J2.TwoFifty.Fifth.Gap
public import J2.TwoTwentyFive.First.Normalize

/-! # Removing the constant, square and linear freedoms without changing the reverse split -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty.Fifth
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q W : Plane K} {J z : K} {γ : ℤ}

structure Edge (Q : Plane K) (γ : ℤ) : Prop where
  right : Level (dir 1 γ) Q 50
  which : γ = 1 ∨ γ = 2 ∧ ¬∃ b, PureRow (dir 1 2) Q 50 b

theorem Edge.sub (h : Edge Q γ) (hw : Bound (dir 1 γ) W (40*γ+10)) : Edge (Q-W) γ := by
  have hh := h.which
  refine ⟨h.right.sub (hw.mono (by rw [dir_one]; omega)),?_⟩
  rcases hh with hh|⟨rfl,hh⟩
  · exact Or.inl hh
  refine Or.inr ⟨rfl,?_⟩
  simpa only [PureRow,faceCol,map_sub,hw.face_zero (by decide : 40*(2:ℤ)+10 < ↑(50:ℕ)*dir 1 2 1),
    sub_zero] using hh

structure Ready (P Q : Plane K) (z J : K) (γ : ℤ) extends Frame P Q z J where
  edge : Edge Q γ
  fourth : entry P 20 0 = 0
  square : entry Q 10 32 = 0
  linear : entry Q 30 16 = 0

variable [CharZero K] [IsAlgClosed K]

theorem Frame.normalize (h : Frame P Q z J) (e : Edge Q γ) :
    ∃ U V, Ready U V z J γ := by
  have hl : Level (dir 1 γ) P 20 := by
    rcases e.which with rfl|⟨rfl,_⟩
    · exact h.toPair.left₁ e.right
    · exact h.toPair.left₂ e.right
  let a := entry Q 10 32/z^8
  let V := Q-C a*(x K^10*P^2)
  let b := entry V 30 16/z^4
  let c := entry P 20 0
  have h₀ : entry (P^2) 0 32 = z^8 := by
    have he : border (P^2) = Polynomial.X^32*(Polynomial.X+Polynomial.C z)^8 := by
      rw [map_pow,h.p,mul_pow,← pow_mul,← pow_mul]
    exact TwoTwentyFive.Full.base he
  have he : Edge V γ := e.sub (by
    apply ((((bound_x K _).pow 10).mul (hl.pow 2)).C_mul a).mono
    norm_num; omega)
  have h₁ : localJac 20 50 P (x K^10*P^2) = 0 := by
    have hh := localJac_pow 20 20 P P 2
    rw [show localJac 20 20 P P = 0 by unfold localJac; ring,mul_zero] at hh
    have hp := localJac_pad (show (40:ℤ) ≤ 50 by decide) 20 P (P^2)
    rw [show localJac 20 40 P (P^2) = 0 from hh,mul_zero] at hp
    exact hp
  have h₂ : localJac 20 50 P (x K^30*P) = 0 := by
    have hp := localJac_pad (show (20:ℤ) ≤ 50 by decide) 20 P P
    rw [show localJac 20 20 P P = 0 by unfold localJac; ring,mul_zero] at hp
    exact hp
  have h₃ (R : Plane K) : localJac 50 20 R (x K^20) = 0 := by
    have hx : radial 20 (x K^20) = 0 := by
      rw [radial,scaled_diff_pow,pderiv_X_self,mul_one]
      norm_num
    rw [localJac,hx,pderiv_pow,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1)]
    ring
  refine ⟨P-C c*x K^20,V-C b*(x K^30*P),
    ⟨⟨⟨h.zn,h.jn,by simp [h.p],by simp [V,h.q],?_⟩,h.low.sub ?_,(h.high.sub ?_).sub ?_⟩,
      he.sub ?_,?_,?_,?_⟩⟩
  · unfold V
    rw [localJac_swap,localJac_sub,localJac_C_mul,h₃,mul_zero,sub_zero,localJac_swap,neg_neg,
      localJac_sub,localJac_C_mul,h₂,mul_zero,sub_zero,localJac_sub,localJac_C_mul,
      h₁,mul_zero,sub_zero,h.source]
  · exact (((bound_x _ _).pow 20).C_mul c).mono (by decide)
  · exact ((((bound_x _ _).pow 10).mul (h.low.pow 2)).C_mul a).mono (by decide)
  · exact ((((bound_x _ _).pow 30).mul h.low).C_mul b).mono (by decide)
  · apply ((((bound_x _ _).pow 30).mul hl).C_mul b).mono
    have := e.which
    norm_num; omega
  · have ht := entry_xy (K := K) 20 0 20 0
    simp only [pow_zero,mul_one,ite_true,and_self] at ht
    rw [entry_sub,entry_scale,ht,mul_one]
    exact sub_self _
  · rw [entry_sub,entry_scale,entry_x_pow_mul (by decide : 10 < 30),mul_zero,sub_zero]
    unfold V a
    rw [entry_sub,entry_scale,entry_pad (P^2) 0 32 10,h₀,div_mul_cancel₀ _ (pow_ne_zero _ h.zn),sub_self]
  · unfold b
    rw [entry_sub,entry_scale,entry_pad P 0 16 30,TwoTwentyFive.Full.base h.p,
      div_mul_cancel₀ _ (pow_ne_zero _ h.zn),sub_self]

end J2.TwoFifty.Fifth
