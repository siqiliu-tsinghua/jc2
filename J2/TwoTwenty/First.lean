module

public import J2.TwoTwenty.Shear

/-! # The affine vector field determined by the first source correction -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {r s : ℕ} {δ J : K}
  {f g F G H I U V b : Polynomial K}

local notation "D" => GD.radial

def action (r : ℕ) (U V f : Polynomial K) :=
  (r:Polynomial K)*V*f-U*D f

structure First (r s : ℕ) (δ : K) (f g F G U V : Polynomial K) : Prop where
  du : U.natDegree ≤ 1
  dv : V.natDegree ≤ 1
  source : 6*V = D U + 26*U + 3*(C δ*X)
  one : F = action r U V f
  two : G = action s U V g

theorem LocalFrame.factor (h : LocalFrame r s δ J f g F G H I)
    (hz : (wedge r s f g F G).coeff 5 = 0) :
    ∃ U, U.natDegree ≤ 1 ∧ wedge r s f g F G = C J*X^31*U := by
  have ht := h.types
  have hc := cramer_first (k := 1) (m := 6) (r := r) (s := s) (by omega) f g F G
  rw [h.first,h.pure.eqn,show 5*1 = 5 by rfl] at hc
  apply extract h.pure.jn
  · apply wedge_degree
    · have := h.dG
      rw [h.pure.df]
      omega
    · have := h.dF
      rw [h.pure.dg]
      omega
  apply operator_low (r := r) (m := 6) (n := 5) (by omega) h.pure.f0 _ (fun _ => hz)
  rw [show operator r 6 5 f (wedge r s f g F G) = (6:Polynomial K)*(C J*X^31)*F -
    (r:Polynomial K)*f*(3*(C δ*X)*(C J*X^31)) by push_cast at hc; linear_combination -hc]
  exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)

theorem Frame.factor (h : Frame r s δ J f g F G H I b)
    (hz : (wedge r s f g F G).coeff 5 = 0) :
    ∃ U, U.natDegree ≤ 1 ∧ wedge r s f g F G = C J*X^31*U :=
  h.toLocalFrame.factor hz

theorem affine (U : Polynomial K) (δ : K) (hu : U.natDegree ≤ 1) :
    ∃ V : Polynomial K, V.natDegree ≤ 1 ∧ 6*V = D U + 26*U + 3*(C δ*X) := by
  let p := D U+26*U+3*(C δ*X)
  refine ⟨C (6:K)⁻¹*p, (natDegree_C_mul_le ..).trans ?_,?_⟩
  · have h₁ := natDegree_C_mul_le (26:K) U
    have h₂ := natDegree_C_mul_le (3:K) (C δ*X)
    rw [map_ofNat] at h₁ h₂
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le ((GD.radial_le _).trans hu) (h₁.trans hu)))
      (h₂.trans ((natDegree_C_mul_le ..).trans_eq natDegree_X)))
  · rw [← mul_assoc,← map_ofNat C 6,← map_mul,mul_inv_cancel₀ (by norm_num : (6:K) ≠ 0),
      map_one,one_mul]

theorem LocalFrame.vector (h : LocalFrame r s δ J f g F G H I)
    (hz : (wedge r s f g F G).coeff 5 = 0) :
    ∃ U V, First r s δ f g F G U V := by
  obtain ⟨U,hu,hw⟩ := h.factor hz
  obtain ⟨V,hv,he⟩ := affine U δ hu
  have hrs : r+s = 6+1 := by have := h.types; omega
  have hn : (6:Polynomial K)*(C J*X^31) ≠ 0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (C_ne_zero.mpr h.pure.jn) (pow_ne_zero _ X_ne_zero))
  refine ⟨U,V,hu,hv,he,?_,?_⟩
  · have hc := cramer_first hrs f g F G
    rw [h.first,h.pure.eqn,hw,shift_operator] at hc
    push_cast at hc
    apply mul_left_cancel₀ hn
    rw [action]
    linear_combination hc - (r:Polynomial K)*f*C J*X^31*he
  · have hc := cramer_second hrs f g F G
    rw [h.first,h.pure.eqn,hw,shift_operator] at hc
    push_cast at hc
    apply mul_left_cancel₀ hn
    rw [action]
    linear_combination hc - (s:Polynomial K)*g*C J*X^31*he

theorem Frame.vector (h : Frame r s δ J f g F G H I b)
    (hz : (wedge r s f g F G).coeff 5 = 0) :
    ∃ U V, First r s δ f g F G U V :=
  h.toLocalFrame.vector hz

theorem LocalFrame.leading (h : LocalFrame r s δ J f g F G H I) (hv : First r s δ f g F G U V) :
    V.coeff 0 = 1 ∧ U.coeff 0 = 3/13 := by
  have hh := h.lead
  rw [hv.one,action,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,eval_natCast,eval_mul,
    ← coeff_zero_eq_eval_zero f,h.pure.f0,← coeff_zero_eq_eval_zero (D f),GD.radial_coeff] at hh
  have hn : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.types; omega)
  have h₁ : V.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    apply mul_left_cancel₀ hn
    simpa using hh
  have hs := congrArg (fun p : Polynomial K => p.coeff 0) hv.source
  norm_num [coeff_zero_eq_eval_zero,GD.radial,eval_mul,eval_add] at hs
  rw [coeff_zero_eq_eval_zero] at h₁
  refine ⟨by rwa [coeff_zero_eq_eval_zero],?_⟩
  rw [coeff_zero_eq_eval_zero]
  linear_combination (6*h₁-hs)/26

theorem Frame.leading (h : Frame r s δ J f g F G H I b) (hv : First r s δ f g F G U V) :
    V.coeff 0 = 1 ∧ U.coeff 0 = 3/13 :=
  h.toLocalFrame.leading hv

end J2.TwoTwenty
