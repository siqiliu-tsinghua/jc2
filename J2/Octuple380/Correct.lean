module

public import J2.Octuple380.Low

/-! # Removing the translation term in the first variation -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z f g T : K[X]} {i j n m : ℕ}

def corrected (A D B I : K[X]) (J b : K) := resp A D B I - C (J*b)*X^2

theorem Equations.correct (h : Equations A D B I W H J a b) :
    br 3 7 A (corrected A D B I J b) = -7*(B-C b*derivative A)*(C J*X^2) := by
  have he := h.one
  norm_num [corrected,br,derivative_mul,derivative_pow] at he ⊢
  linear_combination he

theorem System.vanish (h : System A D B I W H J a b) :
    X^3 ∣ br 3 7 A (corrected A D B I J b) := by
  have hx : X ∣ B-C b*derivative A := by
    rw [X_dvd_iff,coeff_sub,coeff_C_mul,coeff_derivative,h.foot]
    simp
  obtain ⟨U,hu⟩ := hx
  rw [h.correct,hu]
  exact ⟨-7*U*C J,by ring⟩

variable [CharZero K]

theorem three_dvd (ha : A.coeff 0 = 0) (hl : A.coeff 1 ≠ 0)
    (hv : X^3 ∣ br 3 7 A Z) : X^3 ∣ Z := by
  have h₀ := X_pow_dvd_iff.mp hv 0 (by decide)
  have h₁ := X_pow_dvd_iff.mp hv 1 (by decide)
  have h₂ := X_pow_dvd_iff.mp hv 2 (by decide)
  have hh (P Q : K[X]) (i : ℕ) : (P*Q).coeff i =
      ∑ j ∈ Finset.range (i+1), P.coeff j*Q.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
  simp only [br,mul_assoc,coeff_sub,hh,Finset.sum_range_succ,
    Finset.sum_range_zero,coeff_derivative] at h₀ h₁ h₂
  have hz : Z.coeff 0 = 0 := by
    norm_num [ha] at h₀
    simpa [hl] using h₀
  have ho : Z.coeff 1 = 0 := by
    norm_num [ha,hz] at h₁
    apply mul_left_cancel₀ (mul_ne_zero (show (4 : K) ≠ 0 by norm_num) hl)
    linear_combination -h₁
  have ht : Z.coeff 2 = 0 := by
    norm_num [ha,hz,ho] at h₂
    apply mul_left_cancel₀ hl
    linear_combination -h₂
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  interval_cases i <;> assumption

theorem System.cube (h : System A D B I W H J a b) :
    X^3 ∣ corrected A D B I J b := three_dvd h.a0 h.linear h.vanish

theorem System.corrected_degree (h : System A D B I W H J a b) :
    (corrected A D B I J b).natDegree = 21 := by
  have hn : corrected A D B I J b ≠ 0 := by
    intro hz
    have he := h.correct
    rw [hz,show br 3 7 A 0 = 0 by simp [br]] at he
    have hb := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp he.symm).resolve_right
        (mul_ne_zero (C_ne_zero.mpr h.jn) (pow_ne_zero _ X_ne_zero)))).resolve_left
          (by norm_num))
    have hd := h.db
    rw [hb] at hd
    by_cases hu : b = 0
    · simp [hu] at hd
    rw [natDegree_C_mul hu,natDegree_derivative,h.da] at hd
    contradiction
  have hc := natDegree_le_of_dvd h.cube hn
  rw [natDegree_X_pow] at hc
  by_contra he
  have hv := br_degree (i := 3) (l := 7) h.an hn (by rw [h.da]; omega)
  rw [h.correct,h.da] at hv
  have hh : (-7*(B-C b*derivative A)*(C J*X^2)).natDegree ≤ 10 := by
    have h₁ := h.db
    have h₂ := h.da
    compute_degree
    omega
  omega

end J2.Octuple380
