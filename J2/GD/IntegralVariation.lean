module

public import J2.GD.QuadraticVariation

/-! # Removing an integral resonance of the linearized angle equation -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A N : K[X]} {m d : ℕ}

theorem integral_part (ha : 0 < A.natDegree) (hm : 0 < m)
    (he : (theta m 1 A N).natDegree ≤ A.natDegree+d) :
    ∃ c : K, (N-C c*A^m).natDegree ≤ d := by
  have ha' := ne_zero_of_natDegree_gt ha
  have resonance (W : K[X]) (hw : (theta m 1 A W).natDegree ≤ A.natDegree+d)
      (hn : d < W.natDegree) : W.natDegree = m*A.natDegree := by
    by_contra h
    have hw' := ne_zero_of_natDegree_gt (lt_of_le_of_lt (Nat.zero_le _) hn)
    have hd := (theta_degree (m := m) (n := 1) ha' hw' (by rw [one_mul];exact Ne.symm h)).2
    omega
  by_cases hn : N.natDegree ≤ d
  · exact ⟨0,by simpa using hn⟩
  have hn' := ne_zero_of_natDegree_gt (show 0 < N.natDegree by omega)
  have h := resonance _ he (by omega)
  obtain ⟨c,hc⟩ := lower_natDegree (pow_ne_zero _ ha') hn' (by rw [natDegree_pow]; exact h.symm)
    (by omega)
  have hh : (theta m 1 A (N-C c*A^m)).natDegree ≤ A.natDegree+d := by
    have hz : theta m 1 A (A^m) = 0 := by
      rw [theta_eq,derivative_pow,map_natCast,Nat.cast_one,one_mul,
        show A^m = A*A^(m-1) from by rw [← pow_succ',Nat.sub_add_cancel hm]]
      ring
    rw [theta_sub,theta_scale,hz,mul_zero,sub_zero]
    exact he
  refine ⟨c,?_⟩
  by_contra! h'
  have := resonance _ hh h'
  omega

theorem integral_variation (ha : 0 < A.natDegree) (hm : 0 < m) (hz : A.coeff 0 = 0)
    (hd : d ≤ m) (hv : X^d ∣ N) (he : (theta m 1 A N).natDegree ≤ A.natDegree+d) :
    ∃ k c : K, N = C k*X^d+C c*A^m := by
  obtain ⟨c,hc⟩ := integral_part ha hm he
  obtain ⟨V,hV⟩ := dvd_sub hv (dvd_mul_of_dvd_right
    ((pow_dvd_pow X hd).trans (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) m)) (C c))
  have h₀ : V.natDegree = 0 := by
    by_cases h : V = 0
    · rw [h,natDegree_zero]
    rw [hV,natDegree_mul (pow_ne_zero _ X_ne_zero) h,natDegree_X_pow] at hc
    omega
  refine ⟨V.coeff 0,c,?_⟩
  rw [← eq_C_of_natDegree_eq_zero h₀]
  linear_combination hV

/-- For the i-th deformation of a row of degree r, the scalar operator
on the determinant has exponent (r+s-i)/r. -/
theorem variation_theta {B p q : K[X]} {r s i : ℕ} {L : K}
    (he : r+s = m*r+i)
    (hL : r*A*derivative B-s*derivative A*B = C L)
    (h : ((r:K[X])-i)*p*derivative B-s*derivative p*B +
      r*A*derivative q-((s:K[X])-i)*derivative A*q = 0) :
    theta m 1 A (s*B*p-r*A*q) = -(m:K[X])*C L*(X*p) := by
  have he' : (r:K[X])+s = m*r+i := by exact_mod_cast he
  rw [theta_eq]
  simp only [map_sub,derivative_mul,derivative_natCast,Nat.cast_one]
  linear_combination X*A*h - m*X*p*hL + X*A*(derivative A*q-p*derivative B)*he'

end J2.GD
