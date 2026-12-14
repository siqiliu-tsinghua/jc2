module

public import J2.IntegralAxis.Equation
public import J2.GD.Jet.Quadratic

/-! # The root polynomial and the missing coefficients of its fourth power -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

structure Root (k : ℕ) (f g φ : Polynomial K) : Prop where
  df : f.natDegree ≤ 3*k
  dg : g.natDegree ≤ 4*k
  base : φ.coeff 0 = 1
  center : φ.coeff 1 = 0
  cube : Agree (7*k-1) f (φ^3)
  fourth : Agree (7*k-1) g (φ^4)
  distinct : f^4 ≠ g^3

theorem Root.f0 (h : Root k f g φ) (hk : 0 < k) : f.coeff 0 = 1 := by
  rw [h.cube.coeff (by omega : 0 < 7*k-1),coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,h.base,one_pow]

theorem Root.g0 (h : Root k f g φ) (hk : 0 < k) : g.coeff 0 = 1 := by
  rw [h.fourth.coeff (by omega : 0 < 7*k-1),coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,h.base,one_pow]

theorem Root.powers (h : Root k f g φ) : Agree (7*k-1) (f^4) (g^3) := by
  have he := h.cube.pow 4
  rw [← pow_mul,Nat.mul_comm 3 4,pow_mul] at he
  exact he.trans (h.fourth.pow 3).symm

theorem not_power (hj : j ≠ 0) (ht : GD.theta 4 3 f g = C j*X^q)
    (hf : f.eval 0 = 1) : f^4 ≠ g^3 := by
  intro he
  have hz : derivative (f^4) = derivative (g^3) := congrArg derivative he
  norm_num [derivative_pow,map_ofNat] at hz
  have hm : f^4*GD.theta 4 3 f g = 0 := by
    rw [GD.theta_eq]
    push_cast
    linear_combination X*f*g*hz - 3*X*f*derivative g*he
  rw [ht] at hm
  have hn : f ≠ 0 := by intro hh; simp [hh] at hf
  exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (C_ne_zero.mpr hj) (pow_ne_zero _ X_ne_zero)) hm

theorem HasLayout.root [CharZero K] (h : HasLayout K k) :
    ∃ (s u j a b c : K) (f g φ : Polynomial K), Root k f g φ ∧ j ≠ 0 ∧
      GD.theta 4 3 f g = C j*X^(7*k-1) ∧ (a ≠ 0 ∨ s ≠ 0 ∨ u ≠ 0) ∧
      Agree (2*k+2) (X*cubeFlow k s u φ) (RHS k a b c φ) := by
  obtain ⟨s,u,j,v,w,a,b,c,d,A,B,H,M,hl,ha,hb,hz⟩ := h.normalize
  have hk := hl.hk
  obtain ⟨hj,ht⟩ := hl.angle_jet ha hb
  obtain ⟨φ,hφ⟩ := jet_exists 1 (7*k-1) (by decide : 0 < 3) hj.base
  have he := hφ.congr.symm
  rw [pow_one] at he
  refine ⟨s,u,j,a,b,c,_,_,φ,?_,hl.jn,ht,(hl.leading hz).1,
    hl.equation hz hφ.value (he.lower (by omega))⟩
  refine ⟨natDegree_reflect_le.trans (max_le le_rfl hl.degA.le),
    natDegree_reflect_le.trans (max_le le_rfl hl.degB.le),
    by rw [coeff_zero_eq_eval_zero,hφ.value],?_,he,?_,not_power hl.jn ht hj.base⟩
  · have h₁ := hφ.first_coeff (by omega)
    rw [coeff_reflect,revAt_le (by omega),hz,mul_zero,Nat.cast_ofNat] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  have h₄ : Jet 4 3 (7*k-1) (reflect (3*k) A) (φ^4) := by
    refine ⟨by decide,hj.base,by rw [eval_pow,hφ.value,one_pow],?_⟩
    rw [← pow_mul,Nat.mul_comm 4 3,pow_mul]
    exact he.symm.pow 4
  exact Agree.of_coeff (hj.unique h₄)

end J2.IntegralAxis
