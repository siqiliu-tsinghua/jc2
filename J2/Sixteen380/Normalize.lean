module

public import J2.Sixteen380.Reduction
public import J2.Sixteen380.Shape

/-! # Normalizing the three reciprocal positions with a common eleventh root -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial

variable {K : Type*} [Field K] {a b c t x u v w d e f k l m J δ : K}

private theorem difference (ha : a ≠ t) (hb : b ≠ t) (hx : x ≠ 0)
    (hu : u = (a-t)⁻¹/x) (hv : v = (b-t)⁻¹/x) :
    u-v = -(a-b)*x*u*v := by
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  rw [hu,hv]
  field_simp
  ring

private theorem transport {B D : K}
    (hδ : δ^11 = common J*x^33*(u*v*w)^13) (hδ₀ : δ ≠ 0)
    (hn : d^11*k*B^13 = common J*(x*u)^7) (hD : D = B*x^2*u*(u*v*w)) :
    (d/δ)^11*k*D^13 = u^20 := by
  rw [div_pow,hD,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 11 hδ₀),hδ]
  linear_combination x^26*u^13*(u*v*w)^13*hn

private theorem rescale_weight (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) (hx : x ≠ 0)
    (hu : u = (a-t)⁻¹/x) (hv : v = (b-t)⁻¹/x) (hw : w = (c-t)⁻¹/x)
    (hδ : δ^11 = common J*x^33*(u*v*w)^13) (hδ₀ : δ ≠ 0)
    (he : d^11*k*((a-b)*(a-c))^13*(a-t)^7 = common J) :
    (d/δ)^11*k*((u-v)*(u-w))^13 = u^20 := by
  have ha' : (a-t)*(x*u) = 1 := by
    rw [hu,mul_div_cancel₀ _ hx,mul_inv_cancel₀ (sub_ne_zero.mpr ha)]
  have hn : d^11*k*((a-b)*(a-c))^13 = common J*(x*u)^7 := by
    rw [← he,mul_assoc (_ * _ * _),← mul_pow,ha',one_pow,mul_one]
  have hD : (u-v)*(u-w) = (a-b)*(a-c)*x^2*u*(u*v*w) := by
    rw [difference ha hb hx hu hv,difference ha hc hx hu hw]
    ring
  exact transport hδ hδ₀ hn hD

theorem incompatible [CharZero K] [IsAlgClosed K] {L : K[X]}
    (ha : a ≠ t) (hb : b ≠ t) (hc : c ≠ t) (hj : J ≠ 0)
    (hL : L.natDegree ≤ 8)
    (h : FivePair.Relation ((X-C a)*((X-C b)*(X-C c))) (X-C t) L 1)
    (hk : Angle k) (hl : Angle l) (hm : Angle m)
    (hd : d^11*k*((a-b)*(a-c))^13*(a-t)^7 = common J)
    (he : e^11*l*((b-c)*(b-a))^13*(b-t)^7 = common J)
    (hf : f^11*m*((c-a)*(c-b))^13*(c-t)^7 = common J) (hs : d+e+f = 0) : False := by
  let x := -((a-t)⁻¹+(b-t)⁻¹+(c-t)⁻¹)
  let y := (a-t)⁻¹*(b-t)⁻¹+(a-t)⁻¹*(c-t)⁻¹+(b-t)⁻¹*(c-t)⁻¹
  let z := -((a-t)⁻¹*(b-t)⁻¹*(c-t)⁻¹)
  obtain ⟨h₁,h₂⟩ := root_shape ha hb hc hL h (x := x) (y := y) (z := z) rfl rfl rfl
  have h₃ := sub_ne_zero.mpr ha
  have h₄ := sub_ne_zero.mpr hb
  have h₅ := sub_ne_zero.mpr hc
  have hz : z ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero h₃)
    (inv_ne_zero h₄)) (inv_ne_zero h₅))
  have hx := unit_linear h₁ h₂ hz
  obtain ⟨h₆,h₇⟩ := rescale h₁ h₂ hx
  let u := (a-t)⁻¹/x
  let v := (b-t)⁻¹/x
  let w := (c-t)⁻¹/x
  have hu : u+v+w = -1 := by
    rw [show u+v+w = -x/x by unfold u v w x; rw [neg_neg,← add_div,← add_div],
      neg_div,div_self hx]
  have hv : u*v+u*w+v*w = y/x^2 := by
    unfold u v w y
    rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,← add_div,← add_div,pow_two]
  have hw : u*v*w = -(z/x^3) := by
    unfold u v w z
    rw [div_mul_div_comm,div_mul_div_comm,neg_div,neg_neg,pow_succ,pow_two]
  obtain ⟨δ,hδ⟩ := IsAlgClosed.exists_pow_nat_eq (common J*x^33*(u*v*w)^13)
    (by decide : 0 < 11)
  have hδ₀ : δ ≠ 0 := by
    have hn : common J*x^33*(u*v*w)^13 ≠ 0 := by
      rw [hw]
      exact mul_ne_zero (mul_ne_zero (by simp [common,hj]) (pow_ne_zero 33 hx))
        (pow_ne_zero 13 (neg_ne_zero.mpr (div_ne_zero hz (pow_ne_zero 3 hx))))
    exact fun hzero => hn (by rw [← hδ,hzero,zero_pow (by decide)])
  exact Orbit.impossible h₆ h₇ hu hv hw hk hl hm
    (rescale_weight ha hb hc hx rfl rfl rfl hδ hδ₀ hd)
    (rescale_weight hb hc ha hx rfl rfl rfl (by rw [hδ,show v*w*u = u*v*w by ac_rfl]) hδ₀ he)
    (rescale_weight hc ha hb hx rfl rfl rfl (by rw [hδ,show w*u*v = u*v*w by ac_rfl]) hδ₀ hf)
    (by rw [← add_div,← add_div,hs,zero_div])

end J2.Sixteen380
