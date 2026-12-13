module

public import J2.ThreeFives.Shear

/-! # The first angular correction has a single scalar parameter -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial
open TwoTwenty (wedge operator operator_low wedge_degree extract shift_operator)

theorem linear_formula (r s k : ℕ) (f g F G : Polynomial K) :
    linear r s k f g F G = -D (wedge r s f g F G)+
      ((r:Polynomial K)+s-k)*(D f*G-F*D g)+3*(k:Polynomial K)*wedge r s f g F G := by
  simp only [linear,pair,wedge,GD.radial,map_sub,derivative_mul,derivative_natCast,Nat.cast_zero]
  ring

theorem cramer_first (hm : r+s = m+k) (f g F G : Polynomial K) :
    (m:Polynomial K)*GD.theta s r f g*F = (r:Polynomial K)*f*linear r s k f g F G +
      operator r m (3*k) f (wedge r s f g F G) := by
  have he : (r:Polynomial K)+s-k = m := by
    rw [← Nat.cast_add,hm,Nat.cast_add,add_sub_cancel_right]
  rw [linear_formula,he,operator,Nat.cast_mul,Nat.cast_ofNat,GD.theta,wedge]
  ring

theorem cramer_second (hm : r+s = m+k) (f g F G : Polynomial K) :
    (m:Polynomial K)*GD.theta s r f g*G = (s:Polynomial K)*g*linear r s k f g F G +
      operator s m (3*k) g (wedge r s f g F G) := by
  have he : (r:Polynomial K)+s-k = m := by
    rw [← Nat.cast_add,hm,Nat.cast_add,add_sub_cancel_right]
  rw [linear_formula,he,operator,Nat.cast_mul,Nat.cast_ofNat,GD.theta,wedge]
  ring

theorem Axis.zero (h : Axis e L b d f F H) : F.coeff 0 = 0 := by
  have hh := X_pow_dvd_iff.mp h.mean 0 (by decide)
  simpa [firstRow,grad,alpha,coeff_zero_eq_eval_zero] using hh

def flow (e i : ℕ) (v : K) (f : Polynomial K) :=
  C v*X*((5*(e:Polynomial K)+(i:Polynomial K))*f-2*D f)

variable [CharZero K]

theorem Layers.affine (h : Layers r s J u L b d f g F G H I)
    (hz : (wedge r s f g F G).coeff 3 = 0) :
    ∃ U, U.natDegree ≤ 1 ∧ wedge r s f g F G = C J*X^17*U := by
  have hrs := h.pure.total
  have hc := cramer_first (k := 1) (m := 6) (r := r) (s := s) (by omega) f g F G
  rw [h.rows.first,h.pure.equation,show 3*1 = 3 by rfl,mul_zero,zero_add] at hc
  apply extract h.pure.jn
  · apply wedge_degree
    · have := h.dG
      have := h.pure.df
      omega
    · have := h.dF
      have := h.pure.dg
      omega
  apply operator_low (r := r) (m := 6) (n := 3) (by have := h.pure.left; omega) h.pure.f0 _
    (fun _ => hz)
  rw [← hc]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

omit [CharZero K] in
theorem flow_formula (e : ℕ) (v : K) (f : Polynomial K) :
    6*flow e 0 v f =
      (e:Polynomial K)*f*(D (C (2*v)*X)+(17-3)*(C (2*v)*X))-6*D f*(C (2*v)*X) := by
  simp only [flow,GD.radial,derivative_C_mul,derivative_X,Nat.cast_zero]
  rw [map_mul,map_ofNat]
  ring

theorem Layers.first (h : Layers r s J u L b d f g F G H I)
    (hz : (wedge r s f g F G).coeff 3 = 0) :
    ∃ v : K, F = flow r 0 v f ∧ G = flow s 0 v g := by
  obtain ⟨U,hU,hw⟩ := h.affine hz
  have hrs : r+s = 6+1 := h.pure.total
  have hc := cramer_first hrs f g F G
  have hv := cramer_second hrs f g F G
  rw [h.rows.first,h.pure.equation,hw,shift_operator,mul_zero,zero_add,mul_assoc,
    mul_left_comm _ _ F] at hc
  have hn := mul_ne_zero (C_ne_zero.mpr h.pure.jn) (pow_ne_zero 17 (X_ne_zero (R := K)))
  have hp := mul_left_cancel₀ hn hc
  rw [h.rows.first,h.pure.equation,hw,shift_operator,mul_zero,zero_add,mul_assoc,
    mul_left_comm _ _ G] at hv
  have hq := mul_left_cancel₀ hn hv
  push_cast at hp hq
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) hp
  have hf := h.pure.f0
  have hF := h.axis.zero
  rw [coeff_zero_eq_eval_zero] at hf hF
  have hr : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.pure.left; omega)
  norm_num [coeff_zero_eq_eval_zero,GD.radial,hf,hF,hr] at h₀
  have he : U = C (2*(U.coeff 1/2))*X := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hU]
    rw [coeff_zero_eq_eval_zero,h₀,map_zero,add_zero,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]
  rw [he] at hp hq
  refine ⟨U.coeff 1/2,?_,?_⟩
  · apply mul_left_cancel₀ (show (6:Polynomial K) ≠ 0 by norm_num)
    rw [flow_formula]
    linear_combination hp
  apply mul_left_cancel₀ (show (6:Polynomial K) ≠ 0 by norm_num)
  rw [flow_formula]
  linear_combination hq

theorem Axis.parameter (h : Axis r L b d f (flow r 0 v f) H) (hr : 0 < r)
    (hf : f.coeff 0 = 1) : 5*v = L+3*d := by
  have hh := X_pow_dvd_iff.mp h.mean 1 (by decide)
  have he : f*((r:Polynomial K)*alpha L b)+firstRow r d f (flow r 0 v f) =
      X*(f*(r:Polynomial K)*(C (-L)+C b*X)+C v*(5*(r:Polynomial K)*f-2*D f)-
        C d*(3*(r:Polynomial K)*f-D f)) := by
    simp only [firstRow,flow,alpha,grad,Nat.cast_zero]
    ring
  rw [coeff_zero_eq_eval_zero] at hf
  rw [he,coeff_X_mul _ 0] at hh
  simp only [coeff_zero_eq_eval_zero,eval_add,eval_sub,eval_mul,eval_X,eval_C,GD.radial,
    eval_natCast,eval_ofNat,hf] at hh
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne' : (r:K) ≠ 0)
  linear_combination hh

end J2.ThreeFives
