module

public import J2.TwoFiftyTwo.Triple.Law

/-! # Coupled second and ninth power moments of a triple root -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K]
    {P Q R B U V H : Plane K} {f g l A Z S T : K[X]} {J z a b x y u v : K}

/-- The ratio of the square of the ninth-power moment to the cube
of the second-power moment is fixed up to two rational constants. -/
def Law (J x y : K) : Prop := x ≠ 0 ∧
  (280*y^2+81*J*x^3 = 0 ∨ 112*y^2+135*J*x^3 = 0)

theorem Law.cancel (h : Law J x y) (h' : Law J (-x) (-y)) (hj : J ≠ 0) : False := by
  have hn := mul_ne_zero hj (pow_ne_zero 3 h.1)
  apply hn
  rcases h.2 with a|a <;> rcases h'.2 with b|b
  · linear_combination (a-b)/162
  · linear_combination (2*a-5*b)/837
  · linear_combination (5*a-2*b)/837
  linear_combination (a-b)/270

omit [CharZero K] in
theorem Law.restore (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Law (a*b*J) (b/a*x) (b^2/a*y)) : Law J x y := by
  refine ⟨fun e => h.1 (by rw [e,mul_zero]),?_⟩
  rcases h.2 with h|h <;> field_simp at h
  · left; exact (mul_eq_zero.mp (h.trans (mul_zero _))).resolve_left (pow_ne_zero 4 hb)
  right; exact (mul_eq_zero.mp (h.trans (mul_zero _))).resolve_left (pow_ne_zero 4 hb)

theorem fourth (h : Jet 9 5 5 f l) (hf : f.natDegree ≤ 2) :
    625*l.coeff 4 = 450*f.coeff 2^2-90*f.coeff 1^2*f.coeff 2+9*f.coeff 1^4 := by
  have h₁ := h.first_coeff (by decide)
  have h₂ := h.quadratic hf 0 (by decide)
  have h₃ := h.quadratic hf 1 (by decide)
  have h₄ := h.quadratic hf 2 (by decide)
  have h₀ : l.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  norm_num [h₀] at h₁ h₂ h₃ h₄
  have e₂ : 25*l.coeff 2 = 18*f.coeff 1^2+45*f.coeff 2 := by
    linear_combination (5/2)*h₂+2*f.coeff 1*h₁
  have e₃ : 125*l.coeff 3 = 180*f.coeff 1*f.coeff 2-6*f.coeff 1^3 := by
    linear_combination (25*h₃-f.coeff 1*e₂+65*f.coeff 2*h₁)/3
  linear_combination (125*h₄-6*f.coeff 1*e₃+40*f.coeff 2*e₂)/4

set_option maxHeartbeats 800000 in
theorem law (h : EndForm 5 7 3 7 A Z u (7*J)) (hj : J ≠ 0)
    (hd : S.degree < 15) (hr : S.coeff 14 = x*A.coeff 15) (hdiv : A ∣ Z-S)
    (hd' : T.degree < 15) (hr' : T.coeff 14 = y*A.coeff 15) (hdiv' : A ∣ Z^2-T) :
    Law J x y := by
  obtain ⟨f,g,ht⟩ := h.compress (q := 5) (by norm_num [hj]) (by decide)
    (by decide) (by decide) rfl
  have hu := ht.unit
  have hθ := ht.small.bracket ht.large (pow_ne_zero _ hu) (pow_ne_zero _ hu)
    ht.bp ht.da.le ht.db.le rfl (s := 5) rfl h.eqn
  have hf : f.natDegree ≤ 2 := by have := ht.small.low; omega
  have hz := TwoFiftyTwo.Triple.source_pair ht.jet hf (by have := ht.large.low; omega) hθ
  obtain ⟨p,hp⟩ := jet_exists 2 2 (by decide : 0 < 5) ht.jet.base
  obtain ⟨l,hl⟩ := jet_exists 9 5 (by decide : 0 < 5) ht.jet.base
  have hx := ht.coefficient (p := 1) (j := 1) (e := 2) (w := 0) (d := 1)
    (by decide) (by decide) (by decide) rfl rfl hd (by rwa [pow_one]) (by simpa) hp
  have hy := ht.coefficient (p := 2) (j := 1) (e := 9) (w := 0) (d := 4)
    (by decide) (by decide) (by decide) rfl rfl hd' (by rwa [pow_one]) (by simpa) hl
  have h₁ := hp.first_coeff (by decide)
  have h₂ := fourth hl hf
  norm_num at hx hy h₁ hz
  have he : x = 2*u^2*f.coeff 1/5 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    linear_combination -hx+u^7*h₁/5
  have he' : y = u^9*l.coeff 4 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hu)
    linear_combination -hy
  rw [he,he']
  have ha : f.coeff 1 ≠ 0 := by
    intro hn
    simp [hn,hj,hu] at hz
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) ha)
    (by norm_num),?_⟩
  rcases hz with ⟨hz,hh⟩|⟨hz,hh⟩ <;> field_simp at hz
  · left
    rw [show f.coeff 2 = f.coeff 1^2/5 by linear_combination hh/5] at h₂
    rw [show l.coeff 4 = 9*f.coeff 1^4/625 by linear_combination h₂/625]
    linear_combination (81*8*u^6*f.coeff 1^3/(125*625))*hz
  right
  rw [show f.coeff 2 = 2*f.coeff 1^2/5 by linear_combination hh/5] at h₂
  rw [show l.coeff 4 = 45*f.coeff 1^4/625 by linear_combination h₂/625]
  linear_combination (135*8*u^6*f.coeff 1^3/(125*625))*hz

end J2.TwinTriples
