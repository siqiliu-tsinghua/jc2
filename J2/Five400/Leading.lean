module

public import J2.Five400.Tests
public import J2.Good.Dilation

/-! # Normalize the leading amplitude by a fourth root -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

structure Leading (A B : K[X]) (r v J : K) : Prop where
  pair : EndForm 3 4 3 1 A B r J
  rn : r ≠ 0
  vn : v ≠ 0
  zero : Amplitude A B v
  one : Amplitude A (X*B) 0
  two : Amplitude A (X^2*B) 0

omit [CharZero K] [IsAlgClosed K] in
theorem Valid.amplitude (h : Valid P Q f J b₀) (m : ℕ) :
    Amplitude (border b₀.U) (X^m*border b₀.V) ((b₀.μ (y K^m)).coeff 0) := by
  have he := (h.res.read (y K^m) 0).leading (by decide) (by decide) h.t.pair.da (by simp)
  rwa [coeffX_zero,map_mul,map_pow,border_y] at he

theorem Fitted.leading (h : Fitted P Q R G f l J M o) (i : Fin 5) :
    Leading (border (o i).U) (border (o i).V) (amplitude f 4 (o i).z*(o i).d)
      ((weights o i).eval 0) J := by
  have h₁ := h.sites i
  refine ⟨h₁.t.pair,mul_ne_zero h₁.t.un h₁.t.dn,h.family.ne i,?_,?_,?_⟩
  · simpa only [pow_zero,one_mul,coeff_zero_eq_eval_zero] using h₁.amplitude 0
  · have he := h₁.amplitude 1
    rw [X_pow_dvd_iff.mp (h.centered_moment i (m := 1) (.inl rfl)
      (le_refl 6) (by decide)) 0 (by decide),pow_one] at he
    exact he
  · have he := h₁.amplitude 2
    rw [X_pow_dvd_iff.mp (h.centered_moment i (m := 2) (.inr rfl)
      (by decide : 1 ≤ 6) (by decide)) 0 (by decide)] at he
    exact he

open Good (coeff_dilate derivative_dilate dilate_C dilate_X)

def resize (a t : K) (A : K[X]) := C a*Good.dilate t A

section
omit [CharZero K] [IsAlgClosed K]

theorem resize_coeff (a t : K) (A : K[X]) (i : ℕ) :
    (resize a t A).coeff i = a * (A.coeff i * t^i) := by
  rw [resize,coeff_C_mul,coeff_dilate]

theorem resize_degree (ha : a ≠ 0) (ht : t ≠ 0) (A : K[X]) :
    (resize a t A).natDegree = A.natDegree := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro j hj
    rw [resize_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul,mul_zero]
  · by_cases hA : A = 0
    · simp [hA]
    apply le_natDegree_of_ne_zero
    rw [resize_coeff,coeff_natDegree]
    exact mul_ne_zero ha (mul_ne_zero (leadingCoeff_ne_zero.mpr hA) (pow_ne_zero _ ht))

theorem resize_amp (h : Amplitude A B v) (hd : A.natDegree = 9)
    (ha : a ≠ 0) (ht : t ≠ 0) (he : b*v = w*a*t) :
    Amplitude (resize a t A) (resize b t B) w := by
  obtain ⟨W,hw,hr,T,hT⟩ := h
  refine ⟨resize b t W,?_,?_,T.comp (C t*X)*C (b/a),?_⟩
  · rw [resize_degree ha ht]
    by_cases hb : b = 0
    · simp [resize,hb,hd]
    rwa [resize_degree hb ht]
  · rw [resize_degree ha ht,resize_coeff,hr,← show (resize a t A).coeff (resize a t A).natDegree = (resize a t A).leadingCoeff from coeff_natDegree,resize_degree ha ht,
      resize_coeff,coeff_natDegree,hd]
    norm_num
    linear_combination A.leadingCoeff*t^8*he
  · have hc : C a*C (b/a) = 1*C b := by rw [← map_mul,mul_div_cancel₀ _ ha,one_mul]
    change resize b t B-resize b t W = resize a t A*(Good.dilate t T*C (b/a))
    rw [resize,resize,resize,← mul_sub,← map_sub,hT,map_mul]
    linear_combination -Good.dilate t A*Good.dilate t T*hc

end
omit [CharZero K] [IsAlgClosed K] in
theorem Leading.scale (h : Leading A B r v J) (ht : t ≠ 0)
    (ha : a*(r^3*t^9) = 1) (hb : b*(r^4*t^12) = 1) (hv : b*v = a*t) :
    Leading (resize a t A) (resize b t B) 1 1 (a*b*t*J) := by
  have an : a ≠ 0 := (mul_ne_zero_iff.mp (ha.trans_ne one_ne_zero)).1
  have bn : b ≠ 0 := (mul_ne_zero_iff.mp (hb.trans_ne one_ne_zero)).1
  have g := h.pair
  refine ⟨⟨(resize_degree an ht _).trans g.da,(resize_degree bn ht _).trans g.db,?_,?_,
    fun _ _ he => (he (one_dvd _)).elim,fun _ _ he => (he (one_dvd _)).elim,?_⟩,
    one_ne_zero,one_ne_zero,resize_amp h.zero g.da an ht (by rw [one_mul,hv]),?_,?_⟩
  · rw [resize_coeff,g.leadA,one_pow]; exact ha
  · rw [resize_coeff,g.leadB,one_pow]; exact hb
  · have he := congrArg (Good.dilate t) g.eqn
    simp only [map_sub,map_mul,map_natCast,dilate_C] at he
    simp only [resize,derivative_C_mul,derivative_dilate,map_mul]
    linear_combination C a*C b*C t*he
  · have he := resize_amp h.one g.da an ht (b := b/t) (w := 0) (by ring)
    unfold resize at he
    rw [map_mul,dilate_X,← mul_assoc,← mul_assoc,← map_mul,div_mul_cancel₀ _ ht]
      at he
    simpa only [resize,mul_left_comm,mul_assoc] using he
  · have he := resize_amp h.two g.da an ht (b := b/t^2) (w := 0) (by ring)
    unfold resize at he
    rw [map_mul,map_pow,dilate_X,mul_pow,← mul_assoc,← mul_assoc,← map_pow,
      ← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ ht)] at he
    simpa only [resize,mul_left_comm,mul_assoc] using he

omit [CharZero K] in
theorem Leading.normalize (h : Leading A B r v J) :
    ∃ t : K, t ≠ 0 ∧ r*t^4 = v ∧
      Leading (resize (r^3*t^9)⁻¹ t A) (resize (r^4*t^12)⁻¹ t B) 1 1
        ((r^3*t^9)⁻¹*(r^4*t^12)⁻¹*t*J) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (v/r) (by decide : 0 < 4)
  have tn : t ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 4 ≠ 0)] at ht
    exact div_ne_zero h.vn h.rn ht.symm
  have rn := h.rn
  have hv : r*t^4 = v := by rw [ht,mul_div_cancel₀ _ rn]
  refine ⟨t,tn,hv,h.scale tn (inv_mul_cancel₀ (by positivity))
    (inv_mul_cancel₀ (by positivity)) ?_⟩
  rw [← hv]
  field_simp

end J2.Five400
