module

public import J2.Twenty375.Decic
public import J2.Twenty375.Split
public import J2.HundredEight.FourTerminal

/-! # The original lower axis rules out a thirty-first order contact -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v u γ α β x₀ x₁ : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


private theorem zoom_degree (h : x K^i ∣ P)
    (he : zoom 5 1 P = x K^m*U) (hl : m < i+5*(n+1)) : (border U).natDegree ≤ n := by
  obtain ⟨R,rfl⟩ := h
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hd : X^(i+5*j) ∣ slice (zoom 5 1 (x K^i*R)) j := by
    rw [map_mul,map_pow,show zoom 5 1 (x K) = x K by simp [zoom],
      slice_x_pow_mul,slice_zoom,pow_add,← mul_assoc]
    exact dvd_mul_right _ _
  rw [← entry_row U m j,← he,← slice_coeff]
  exact X_pow_dvd_iff.mp hd m (by omega)

private theorem zoom_source (hp : Bound (inward 5 1) P (-50))
    (hq : Bound (inward 5 1) Q (-75))
    (he : localJac 50 75 P Q = MvPolynomial.C J*x K^121) :
    jac (reindex (inward 5 1) (-50) 1 P) (reindex (inward 5 1) (-75) 1 Q) =
      MvPolynomial.C (-J) := by
  have hj : localJac 0 0 (reindex (inward 5 1) (-50) 1 P)
      (reindex (inward 5 1) (-75) 1 Q) = MvPolynomial.C J*x K^1 := by
    have hw := inward_source hp hq he
    norm_num at hw ⊢
    exact hw
  apply mul_left_cancel₀ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)
  rw [map_neg]
  simp only [jac,localJac,radial,Int.cast_zero,pow_one] at hj ⊢
  linear_combination -hj

private theorem zoom_correction (hh : x K^110 ∣ CommonRow.correction 25 P Q a b)
    (h₁ : zoom 5 1 P = x K^50*U) (h₂ : zoom 5 1 Q = x K^75*V) :
    ((border V)^2-(border U)^3+C a*border U+C b).natDegree ≤ 8 := by
  have hw : zoom 5 1 (CommonRow.correction 25 P Q a b) =
      x K^150*(V^2-U^3+MvPolynomial.C a*U+MvPolynomial.C b) := by
    simp only [CommonRow.correction,map_add,map_mul,map_pow,map_sub,h₁,h₂,
      show zoom 5 1 (x K) = x K by simp [zoom],
      show ∀ t : K, zoom 5 1 (MvPolynomial.C t) = MvPolynomial.C t by simp [zoom]]
    ring
  simpa only [map_add,map_mul,map_sub,map_pow,border_C] using
    zoom_degree hh hw (n := 8) (by decide)

private theorem zoom_division (hh : x K^31 ∣ G^3*Q-P*R)
    (hn : (border G).eval 0 ≠ 0) (h₁ : zoom 5 1 P = x K^50*U)
    (h₂ : zoom 5 1 Q = x K^75*V) (hr : Bound (inward 5 1) R (-25)) :
    ∃ S : K[X], (border V-S*border U).natDegree ≤ 8 := by
  let T := reindex (inward 5 1) (-25) 1 R
  have ht : zoom 5 1 R = x K^25*T := zoom_eq hr
  have hw : zoom 5 1 (G^3*Q-P*R) = x K^75*((zoom 5 1 G)^3*V-U*T) := by
    rw [map_sub,map_mul,map_mul,map_pow,h₁,h₂,ht]
    ring
  let d := (border G).eval 0
  have hd : d^3 ≠ 0 := pow_ne_zero _ hn
  have hl : (C (d^3)*border V-border U*border T).natDegree ≤ 8 := by
    simpa only [d,map_sub,map_mul,map_pow,zoom_border (by decide : 0 < 5) (by decide : 0 < 1)]
      using zoom_degree hh hw (n := 8) (by decide)
  have he := (natDegree_C_mul_le (d^3)⁻¹ _).trans hl
  rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hd,map_one,one_mul,
    mul_comm (border U),← mul_assoc] at he
  exact ⟨_,he⟩

theorem square_contact (hp : border P ≠ 0) (hd : x K^100 ∣ Q^2-P^3)
    (hr : x K^i ∣ G^3*Q-P*R) (hi : i ≤ 100) :
    x K^i ∣ G^6*P-R^2 := by
  apply x_pow_cancel (P := P^2) (by rw [map_pow]; exact pow_ne_zero _ hp)
  rw [show P^2*(G^6*P-R^2) = (G^3*Q-P*R)*(G^3*Q+P*R)-G^6*(Q^2-P^3) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hr _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ hi).trans hd) _)

variable [CharZero K] [IsAlgClosed K]

private theorem no_high_contact (hf : Face 2 3 25 4 25 P Q f J)
    (hz : f.rootMultiplicity 0 = 5)
    (hp : Bound (inward 5 1) P (-50)) (hq : Bound (inward 5 1) Q (-75))
    (hc : x K^110 ∣ CommonRow.correction 25 P Q a b)
    (hd : x K^100 ∣ Q^2-P^3) (hn : (border G).eval 0 ≠ 0)
    (hr : x K^31 ∣ G^3*Q-P*R) : False := by
  have hP := Double.Column.starts hf.first hf.monic.ne_zero hz
  have hQ := Double.Column.starts hf.second hf.monic.ne_zero hz
  have hs := square_contact hP.ne hd hr (by decide)
  have hG : border G ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have h₀ : Starts (G^6*P) (2*5) := by
    have hx := hP.ord
    rw [← row_order_zero] at hx
    exact ⟨by rw [map_mul,map_pow]; exact mul_ne_zero (pow_ne_zero _ hG) hP.ne,
      by rw [← row_order_zero,map_mul,map_pow,
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hG) hP.ne),
        order_pow hG,rootMultiplicity_eq_zero hn,mul_zero,zero_add]; exact hx⟩
  have hw : Bound (inward 5 1) R (-25) := by
    obtain ⟨T,ht⟩ := hs
    have h₁ := starts_sq h₀ ht (by decide)
    exact h₁.square_bound h₀ (by decide) (((nonpos G 5 1).pow 6).mul hp)
      ⟨T,ht⟩ (by decide) (by decide)
  let S := reindex (inward 5 1) (-50) 1 P
  let T := reindex (inward 5 1) (-75) 1 Q
  have h₁ : zoom 5 1 P = x K^50*S := zoom_eq hp
  have h₂ : zoom 5 1 Q = x K^75*T := zoom_eq hq
  obtain ⟨L,hl⟩ := zoom_division hr hn h₁ h₂ hw
  have he : derivative (border S)*(-border (MvPolynomial.pderiv 0 T)) +
      derivative (border T)*border (MvPolynomial.pderiv 0 S) = C (-J) := by
    have hj := congrArg border (zoom_source hp hq hf.equation)
    rw [jac,map_sub,map_mul,map_mul,border_dy,border_dy,border_C] at hj
    unfold S T
    linear_combination hj
  exact decic (A := border S) (B := border T) (hP.column_degree (by decide : 0 < 5) (by decide : 0 < 1) hp)
    (hQ.column_degree (by decide : 0 < 5) (by decide : 0 < 1) hq)
    (zoom_correction hc h₁ h₂)
    (he.trans_ne (C_ne_zero.mpr (neg_ne_zero.mpr hf.jn)))
    (by rw [he,natDegree_C]; decide)
    hl

theorem Fixed.axis (h : Fixed P Q f z J a b) (hn : (border G).eval 0 ≠ 0)
    (hr : x K^31 ∣ G^3*Q-P*R) : False := by
  obtain ⟨w,hw,hp,hq⟩ := h.arc
  have hv : translateY w (x K) = x K := subst_x _ _
  have ht (t : K) : translateY w (MvPolynomial.C t) = MvPolynomial.C t := subst_C _ _ _
  apply no_high_contact (h.toFace.move hw) h.small hp hq (a := a) (b := b)
    (G := translateY w G) (R := translateY w R)
  · simpa only [CommonRow.correction,map_add,map_sub,map_mul,map_pow,hv,ht] using
      map_dvd (translateY w) h.difference
  · simpa only [map_sub,map_pow,hv] using map_dvd (translateY w) h.hundred
  · rwa [translateY_border hw]
  simpa only [map_sub,map_mul,map_pow,hv] using map_dvd (translateY w) hr

end J2.Twenty375
