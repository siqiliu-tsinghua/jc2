module

public import J2.TwoTwenty.Ends

/-! # Cramer's identities for the first two corrections -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {r s m k n : ℕ} {f g F G U W : Polynomial K}

local notation "D" => GD.radial

theorem D_mul (p q : Polynomial K) : D (p*q) = D p*q+p*D q := by
  simp only [GD.radial,derivative_mul]
  ring

theorem D_X_pow (n : ℕ) : D ((X:Polynomial K)^n) = (n:Polynomial K)*X^n := by
  unfold GD.radial
  rw [scaled_derivative_pow,derivative_X,mul_one]

theorem D_const (c : K) (p : Polynomial K) : D (C c*p) = C c*D p := by
  rw [GD.radial,derivative_C_mul,GD.radial]
  ring

def wedge (r s : ℕ) (f g F G : Polynomial K) :=
  (r:Polynomial K)*f*G-(s:Polynomial K)*g*F

def operator (r m n : ℕ) (f W : Polynomial K) :=
  (r:Polynomial K)*(f*(D W-(n:Polynomial K)*W))-(m:Polynomial K)*(D f*W)

theorem linear_formula (r s k : ℕ) (f g F G : Polynomial K) :
    linear r s k f g F G = -D (wedge r s f g F G)+
      ((r:Polynomial K)+s-k)*(D f*G-F*D g)+5*(k:Polynomial K)*wedge r s f g F G := by
  simp only [linear,pair,wedge,GD.radial,map_sub,derivative_mul,derivative_natCast,Nat.cast_zero]
  ring

theorem cramer_first (hm : r+s = m+k) (f g F G : Polynomial K) :
    (m:Polynomial K)*GD.theta s r f g*F = (r:Polynomial K)*f*linear r s k f g F G +
      operator r m (5*k) f (wedge r s f g F G) := by
  have he : (r:Polynomial K)+s-k = m := by
    rw [← Nat.cast_add,hm,Nat.cast_add,add_sub_cancel_right]
  rw [linear_formula,he,operator,Nat.cast_mul,Nat.cast_ofNat,GD.theta,wedge]
  ring

theorem cramer_second (hm : r+s = m+k) (f g F G : Polynomial K) :
    (m:Polynomial K)*GD.theta s r f g*G = (s:Polynomial K)*g*linear r s k f g F G +
      operator s m (5*k) g (wedge r s f g F G) := by
  have he : (r:Polynomial K)+s-k = m := by
    rw [← Nat.cast_add,hm,Nat.cast_add,add_sub_cancel_right]
  rw [linear_formula,he,operator,Nat.cast_mul,Nat.cast_ofNat,GD.theta,wedge]
  ring

theorem product_at {i : ℕ} (f : Polynomial K) (hz : ∀ j < i, W.coeff j = 0) :
    (f*W).coeff i = f.coeff 0*W.coeff i := by
  rw [mul_row,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos i)),Nat.sub_zero]
  intro j hj hn
  have := Finset.mem_range.mp hj
  rw [hz _ (by omega),mul_zero]

theorem operator_low [CharZero K] (hr : 0 < r) (hf : f.coeff 0 = 1)
    (hh : X^k ∣ operator r m n f W) (hn : n < k → W.coeff n = 0) :
    X^k ∣ W := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i = n
    · subst i; exact hn hi
    have hl (j : ℕ) (hj : j < i) := ih j hj (by omega)
    have ht := X_pow_dvd_iff.mp hh i hi
    rw [operator,coeff_sub,coeff_natCast_mul,coeff_natCast_mul,product_at (D f) hl,
      GD.radial_coeff,Nat.cast_zero,zero_mul,zero_mul,mul_zero,sub_zero,
      product_at f (by
        intro j hj
        rw [coeff_sub,GD.radial_coeff,coeff_natCast_mul,hl j hj,mul_zero,mul_zero,sub_zero]),
      hf,one_mul,coeff_sub,GD.radial_coeff,coeff_natCast_mul,← sub_mul] at ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hr.ne'))).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast he))

theorem extract {J : K} (hj : J ≠ 0) (hd : W.natDegree ≤ k+n)
    (hw : X^k ∣ W) : ∃ t, t.natDegree ≤ n ∧ W = C J*X^k*t := by
  obtain ⟨u,rfl⟩ := hw
  by_cases hu : u = 0
  · exact ⟨0,by simp,by simp [hu]⟩
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hd
  refine ⟨C J⁻¹*u,(natDegree_C_mul_le ..).trans (by omega),?_⟩
  rw [mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hj,map_one,one_mul]

theorem wedge_degree (r s : ℕ) (hf : f.natDegree + G.natDegree ≤ k)
    (hg : g.natDegree + F.natDegree ≤ k) :
    (wedge r s f g F G).natDegree ≤ k := by
  unfold wedge
  rw [mul_assoc,mul_assoc (s:Polynomial K),← map_natCast C,← map_natCast C]
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans hf))
    ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans hg)))

theorem shift_operator (r m n k : ℕ) (f U : Polynomial K) (J : K) :
    operator r m n f (C J*X^k*U) =
    C J*X^k*((r:Polynomial K)*f*(D U+((k:Polynomial K)-(n:Polynomial K))*U)-(m:Polynomial K)*D f*U) := by
  rw [operator,D_mul,D_const,D_X_pow]
  ring

end J2.TwoTwenty
