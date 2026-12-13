module

public import J2.Seven.Rows
public import J2.NinetyNine.SixNormalize
public import J2.Double.Square

/-! # The three removable resonances and the invariant fourth one -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Seven
open NinetyNine.Six (gain)

variable {K : Type*} [Field K] [CharZero K] {P Q Z : Plane K} {α J : K} {i : ℕ}

theorem Frame.four (h : Frame P Q α J) (hd : x K^4 ∣ Q^2-P^3) :
    ∃ Q', Frame P Q' α J ∧ x K^5 ∣ Q'^2-P^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := ode_resonance (h.rel (by decide) hZ) (by decide : 4 = 4*1)
    (by decide : 24 = 4+4*5)
  let a := b/2
  have he : b = 2*a := (mul_div_cancel₀ b (by norm_num : (2:K) ≠ 0)).symm
  refine ⟨Q-C a*(x K^4*y K*P),⟨h.an,h.jn,h.hp,h.hq.sub ?_,h.first,
    by simp [h.second],?_⟩,?_⟩
  · exact (((((bound_x K (axis 0)).pow 4).mul (bound_y _ _)).mul h.hp).C_mul _)
  · rw [← h.equation]
    norm_num [br,radial,twist,x,y,pderiv_pow]
    ring
  · apply gain (n := 4) (Z := Z-2*C a*y K*Q*P+C a^2*x K^4*y K^2*P^2)
    · linear_combination hZ
    · simp [h.first,h.second,hb,he,map_ofNat]; ring

theorem Frame.eight (h : Frame P Q α J) (hd : x K^8 ∣ Q^2-P^3) :
    ∃ P', Frame P' Q α J ∧ x K^9 ∣ Q^2-P'^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := ode_resonance (h.rel (by decide) hZ) (by decide : 8 = 4*2)
    (by decide : 24 = 8+4*4)
  let a := -b/3
  have he : b = -(3*a) := by rw [show 3*a = -b from mul_div_cancel₀ _ (by norm_num),neg_neg]
  refine ⟨P-C a*(x K^8*y K^2),⟨h.an,h.jn,h.hp.sub ?_,h.hq,by simp [h.first],h.second,?_⟩,?_⟩
  · exact ((((bound_x K (axis 0)).pow 8).mul ((bound_y _ _).pow 2)).C_mul _)
  · rw [← h.equation]
    norm_num [br,radial,twist,x,y,pderiv_pow]
    ring
  · apply gain (n := 8)
      (Z := Z+3*C a*y K^2*P^2-3*C a^2*x K^8*y K^4*P+C a^3*x K^16*y K^6)
    · linear_combination hZ
    · simp [h.first,hb,he,map_ofNat]; ring

theorem Frame.twelve (h : Frame P Q α J) (hd : x K^12 ∣ Q^2-P^3) :
    ∃ Q', Frame P Q' α J ∧ x K^13 ∣ Q'^2-P^3 := by
  obtain ⟨Z,hZ⟩ := hd
  obtain ⟨b,hb⟩ := ode_resonance (h.rel (by decide) hZ) (by decide : 12 = 4*3)
    (by decide : 24 = 12+4*3)
  let a := b/2
  have he : b = 2*a := (mul_div_cancel₀ b (by norm_num : (2:K) ≠ 0)).symm
  refine ⟨Q-C a*(x K^12*y K^3),⟨h.an,h.jn,h.hp,h.hq.sub ?_,h.first,
    by simp [h.second],?_⟩,?_⟩
  · exact ((((bound_x K (axis 0)).pow 12).mul ((bound_y _ _).pow 3)).C_mul _)
  · rw [← h.equation]
    norm_num [br,radial,twist,x,y,pderiv_pow]
    ring
  · apply gain (n := 12) (Z := Z-2*C a*y K^3*Q+C a^2*x K^12*y K^6)
    · linear_combination hZ
    · simp [h.second,hb,he,map_ofNat]; ring

theorem Frame.normalize (h : Frame P Q α J) :
    ∃ P' Q' Z, Frame P' Q' α J ∧ Q'^2-P'^3 = x K^16*Z := by
  obtain ⟨Q',h',h₁⟩ := h.four (h.step (by decide) rfl h.initial)
  obtain ⟨P',h'',h₂⟩ := h'.eight (h'.step (by decide) rfl h₁)
  obtain ⟨Q'',h''',h₃⟩ := h''.twelve (h''.step (by decide) rfl h₂)
  obtain ⟨Z,hZ⟩ := h'''.step (by decide) rfl h₃
  exact ⟨P',Q'',Z,h''',hZ⟩

theorem Frame.sixteen (h : Frame P Q α J) (hz : Q^2-P^3 = x K^16*Z) :
    ∃ (c : K) (D : Plane K) (q : Polynomial K),
      Q^2-P^3 = x K^16*(C c*y K^4*P)+x K^17*D ∧
      border D = lin α^2*q ∧ clock α q = Polynomial.C J := by
  obtain ⟨c,hc⟩ := ode_resonance (h.rel (by decide) hz) (by decide : 16 = 4*4)
    (by decide : 24 = 16+4*2)
  let U := x K^16*(C c*y K^4*P)
  have hd : x K^17 ∣ Q^2-P^3-U := by
    apply gain (n := 16) (Z := Z-C c*y K^4*P)
    · unfold U; linear_combination hz
    · rw [map_sub,map_mul,map_mul,map_pow,border_C,border_y,h.first,hc]; ring
  obtain ⟨D,hD⟩ := hd
  have hb : br 8 24 P (Q^2-P^3-U) = 8*C J*Q*x K^17 := by
    rw [← h.defect]
    norm_num [br,radial,twist,U,x,y,pderiv_pow]
    ring
  have he := h.row (by decide) hD hb
  rw [show 17-17 = 0 from rfl,pow_zero,map_one,mul_one] at he
  obtain ⟨q,hq,hh⟩ := ode_seventeen h.an he
  exact ⟨c,D,q,(sub_eq_iff_eq_add'.mp hD),hq,hh⟩

end J2.Seven
