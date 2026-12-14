module

public import J2.GD.Positive.Theta
public import J2.Univariate.ClockRoots

/-! # The quadratic resonance of the Gelfand–Dickey operator -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A N : Polynomial K}

/-- The quadratic resonance is spanned by A². Once removed, a right
hand side of excess degree at most two leaves just a quadratic. -/
theorem quadratic_part (ha : 1 < A.natDegree)
    (he : (theta 2 1 A N).natDegree ≤ A.natDegree+2) :
    ∃ c : K, (N-C c*A^2).natDegree ≤ 2 := by
  have resonance (W : Polynomial K) (hw : (theta 2 1 A W).natDegree ≤ A.natDegree+2)
      (hn : 2 < W.natDegree) : W.natDegree = 2*A.natDegree := by
    by_contra h
    have ha' : A ≠ 0 := by intro e; simp [e] at ha
    have hw' : W ≠ 0 := by intro e; simp [e] at hn
    have hd := (theta_degree (m := 2) (n := 1) ha' hw' (by omega)).2
    omega
  by_cases hn : N.natDegree ≤ 2
  · exact ⟨0,by simpa using hn⟩
  have hn' : N ≠ 0 := by intro e; simp [e] at hn
  have ha' : A ≠ 0 := by intro e; simp [e] at ha
  have h := resonance _ he (by omega)
  obtain ⟨c,hc⟩ := lower_natDegree (pow_ne_zero 2 ha') hn' (by rw [natDegree_pow]; omega)
    (by omega)
  have hh : (theta 2 1 A (N-C c*A^2)).natDegree ≤ A.natDegree+2 := by
    rw [theta_sub,theta_scale,show theta 2 1 A (A^2) = 0 by
      rw [theta_eq,derivative_pow]; push_cast; rw [map_ofNat]; ring,mul_zero,sub_zero]
    exact he
  have hd : (N-C c*A^2).natDegree ≤ 2 := by
    by_contra! h'
    have := resonance _ hh h'
    omega
  exact ⟨c,hd⟩

theorem quadratic_variation (ha : 1 < A.natDegree) (hz : A.coeff 0 = 0)
    (hv : X^2 ∣ N) (he : (theta 2 1 A N).natDegree ≤ A.natDegree+2) :
    ∃ k c : K, N = C k*X^2+C c*A^2 := by
  have hl (W : Polynomial K) (hW : W.natDegree ≤ 2) (hd : X^2 ∣ W) :
      ∃ k : K, W = C k*X^2 := by
    obtain ⟨u,rfl⟩ := hd
    refine ⟨u.coeff 0,?_⟩
    by_cases hu : u = 0
    · simp [hu]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hW
    rw [← eq_C_of_natDegree_eq_zero (show u.natDegree = 0 by omega),mul_comm]
  obtain ⟨c,hd⟩ := quadratic_part ha he
  obtain ⟨k,hk⟩ := hl _ hd (dvd_sub hv (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    (X_dvd_iff.mpr hz) 2) _))
  exact ⟨k,c,sub_eq_iff_eq_add.mp hk⟩

/-- First radial variation at a constant Jacobian of consecutive orders.
The horizontal field has degree at most two. A multiple of A may be
added independently to the variation of B. -/
theorem consecutive_variation {m : ℕ} {B a b : Polynomial K} {L : K}
    (ha : 1 < A.natDegree) (hL : (m:Polynomial K)*A*derivative B-
      (m+1:Polynomial K)*derivative A*B = C L) (hn : L ≠ 0)
    (h : (m-1:Polynomial K)*a*derivative B-(m+1:Polynomial K)*derivative a*B+
      (m:Polynomial K)*A*derivative b-(m:Polynomial K)*derivative A*b = 0)
    (hd : a.natDegree ≤ A.natDegree+1) :
    ∃ (H : Polynomial K) (c : K), H.natDegree ≤ 2 ∧
      2*a = 2*H*derivative A-derivative H*A ∧
      2*(m:Polynomial K)*b =
        2*(m:Polynomial K)*H*derivative B-(m+1:Polynomial K)*derivative H*B-2*C c*A := by
  let N := (m+1:Polynomial K)*B*a-(m:Polynomial K)*A*b
  have ht : theta 2 1 A N = -2*C L*(X*a) := by
    rw [theta_eq]
    unfold N
    norm_num [derivative_mul]
    linear_combination X*A*h - 2*X*a*hL
  obtain ⟨c,hc⟩ := quadratic_part ha (N := N) (by
    rw [ht,show (-2:Polynomial K)*C L = C (-2*L) by rw [map_mul,map_neg,map_ofNat]]
    apply (natDegree_C_mul_le ..).trans
    have := natDegree_mul_le (p := (X:Polynomial K)) (q := a)
    rw [natDegree_X] at this
    omega)
  let H := C (-L⁻¹)*(N-C c*A^2)
  have he : N = -C L*H+C c*A^2 := by
    unfold H
    rw [← mul_assoc,neg_mul,← map_mul,mul_neg,mul_inv_cancel₀ hn,map_neg,map_one]
    ring
  have h₁ : 2*a = 2*H*derivative A-derivative H*A := by
    rw [he,theta_eq] at ht
    norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (C_ne_zero.mpr hn))
    linear_combination ht
  refine ⟨H,c,(natDegree_C_mul_le ..).trans hc,h₁,?_⟩
  apply mul_left_cancel₀ (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
  unfold N at he
  linear_combination -2*he+((m:Polynomial K)+1)*B*h₁-2*H*hL

end J2.GD
