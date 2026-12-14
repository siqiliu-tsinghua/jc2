module

public import J2.IntegralAxis.Tail

/-! # A long gap in the cubic root would force identical powers -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Polynomial GD

variable {K : Type*} [Field K] {P Q : Plane K} {p k n : ℕ} {J j h v w s u a b c d r t : K}
    {R A B F G H I M N U V W T : Polynomial K}
variable {m i l q : ℕ} {f g z e φ ψ : Polynomial K}
local notation "D" => GD.radial

theorem difference (h : Root k f g φ) (hk : 2 ≤ k) (hψ : ψ.eval 0 = 1)
    (hf : f = ψ^3+X^(2*k)*R)
    (hg : 3*g = 3*ψ^4+4*ψ*X^(2*k)*R+(X^(2*k))^2*C w) :
    ∃ Z : Polynomial K,
      X^(2*k+1) ∣ ψ^6*(18*R^2-27*ψ^2*C w)+X^(2*k)*Z ∧
      Z.eval 0 = 44*(R.eval 0)^3-72*R.eval 0*w := by
  let t : Polynomial K := X^(2*k)
  let Z := 44*ψ^3*R^3-72*ψ^5*R*C w+t*(27*R^4-9*ψ^4*C w^2-48*ψ^2*R^2*C w-
    12*t*ψ*R*C w^2-t^2*C w^3)
  have he : t^2*(ψ^6*(18*R^2-27*ψ^2*C w)+t*Z) = 27*f^4-(3*g)^3 := by
    rw [hf,hg]
    unfold Z t
    ring
  have hd : X^(6*k+1) ∣ 27*f^4-(3*g)^3 := by
    rw [show 27*f^4-(3*g)^3 = 27*(f^4-g^3) by ring]
    exact dvd_mul_of_dvd_right (h.powers.lower (by omega : 6*k+1 ≤ 7*k-1)) _
  refine ⟨Z,?_,?_⟩
  · rw [← he,show 6*k+1 = 2*k*2+(2*k+1) by omega,pow_add,pow_mul] at hd
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 (pow_ne_zero _ X_ne_zero))).mp hd
  have ht : t.eval 0 = 0 := by simp [t,show k ≠ 0 by omega]
  simp [Z,ht,hψ]

theorem vanish_square (hk : 2 ≤ k) (hp : (18:K) ≠ 0) (hψ : ψ.eval 0 = 1)
    (hs : ψ.natDegree ≤ k) (hr : R.natDegree ≤ k)
    (hd : X^(2*k+1) ∣ ψ^6*(18*R^2-27*ψ^2*C w)+X^(2*k)*T)
    (ht : T.eval 0 = 44*(R.eval 0)^3-72*R.eval 0*w) : R = 0 ∧ w = 0 := by
  have h₂ : (2:K) ≠ 0 := fun h => hp (by linear_combination 9*h)
  have h₃ : (3:K) ≠ 0 := fun h => hp (by linear_combination 6*h)
  have h₉ : (27:K) ≠ 0 := by rw [show (27:K) = 3^3 by ring]; exact pow_ne_zero _ h₃
  have h₀ : X^(2*k) ∣ 18*R^2-27*ψ^2*C w := by
    apply (xpow_cancel (f := ψ^6) (by simp [hψ])).mp
    exact (dvd_add_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ (by omega : 2*k ≤ 2*k+1)).trans hd)
  have hw := X_pow_dvd_iff.mp h₀ 0 (by omega)
  rw [coeff_zero_eq_eval_zero] at hw
  simp only [eval_sub,eval_mul,eval_pow,eval_C,eval_ofNat,hψ] at hw
  have hT : T.eval 0 = 0 := by
    by_cases hR : R.eval 0 = 0
    · rw [ht,hR]; ring
    have he : X^(2*k) ∣ (18*(R+C (R.eval 0)*ψ))*(R-C (R.eval 0)*ψ) := by
      have hv : C (18*(R.eval 0)^2-27*1^2*w) = 0 := by rw [hw,map_zero]
      simp only [map_sub,map_mul,map_pow,map_ofNat,map_one] at hv
      convert h₀ using 1
      linear_combination -ψ^2*hv
    have hl := (xpow_cancel (by
      simp only [eval_mul,eval_ofNat,eval_add,eval_C,hψ,mul_one,← two_mul]
      exact mul_ne_zero hp (mul_ne_zero h₂ hR))).mp he
    have hz := eq_zero_of_dvd_of_natDegree_lt hl (by
      rw [natDegree_X_pow]
      exact (natDegree_sub_le ..).trans_lt
        ((max_le hr ((natDegree_C_mul_le ..).trans hs)).trans_lt (by omega)))
    have hz' : 18*R^2-27*ψ^2*C w = 0 := by
      rw [sub_eq_zero.mp hz]
      have hv := congrArg C hw
      simp only [map_sub,map_mul,map_pow,map_ofNat,map_one,map_zero] at hv
      linear_combination ψ^2*hv
    rw [hz',mul_zero,zero_add,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero),
      X_dvd_iff,coeff_zero_eq_eval_zero] at hd
    exact hd
  have hR : R.eval 0 = 0 := by
    have h₄ : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by ring]; exact pow_ne_zero _ h₂
    apply eq_zero_of_pow_eq_zero (n := 3)
    apply mul_left_cancel₀ (mul_ne_zero h₃ h₄)
    linear_combination -3*hT + 3*ht + 8*R.eval 0*hw
  have hw' : w = 0 := by
    apply mul_left_cancel₀ h₉
    rw [hR] at hw
    linear_combination -hw
  have h₁ : X ∣ T := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hT])
  have h₂' := (dvd_add_left (show X^(2*k+1) ∣ X^(2*k)*T by
    rw [pow_succ]
    exact mul_dvd_mul_left _ h₁)).mp hd
  rw [hw',map_zero C,mul_zero,sub_zero,← mul_assoc] at h₂'
  have h₃' := (xpow_cancel (by simp only [eval_mul,eval_pow,hψ,one_pow,one_mul,eval_ofNat]; exact hp)).mp h₂'
  exact ⟨eq_zero_of_pow_eq_zero (eq_zero_of_dvd_of_natDegree_lt h₃'
    (by rw [natDegree_X_pow,natDegree_pow]; omega)),hw'⟩

theorem Root.tail (h : Root k f g φ) (hk : 2 ≤ k) (hp : (18:K) ≠ 0) :
    ∃ i, k < i ∧ i < 2*k ∧ φ.coeff i ≠ 0 := by
  by_contra! hn
  let ψ := initial k φ
  have hs : ψ.natDegree ≤ k := initial_degree φ k
  have he : Agree (2*k) φ ψ := by
    apply Agree.of_coeff
    intro i hi
    by_cases h₁ : k < i
    · rw [hn i h₁ hi,coeff_eq_zero_of_natDegree_lt (hs.trans_lt h₁)]
    exact (initial_agree φ k).coeff (by omega)
  have hψ : ψ.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero,← he.coeff (by omega : 0 < 2*k),h.base]
  obtain ⟨R,w,hr,hf,hg⟩ := h.approx hk hs he
  obtain ⟨Z,hd,ht⟩ := difference h hk hψ hf hg
  obtain ⟨rfl,rfl⟩ := vanish_square hk hp hψ hs hr hd ht
  have h₃ : (3:K) ≠ 0 := fun he => hp (by linear_combination 6*he)
  have h₃' : (3:Polynomial K) ≠ 0 := by rw [← map_ofNat C]; exact C_ne_zero.mpr h₃
  simp only [map_zero C,mul_zero,add_zero] at hf hg
  apply h.distinct
  rw [hf,mul_left_cancel₀ h₃' hg,← pow_mul,← pow_mul,Nat.mul_comm]

end J2.IntegralAxis
