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
theorem quadratic_variation (ha : 1 < A.natDegree) (hz : A.coeff 0 = 0)
    (hv : X^2 ∣ N) (he : (theta 2 1 A N).natDegree ≤ A.natDegree+2) :
    ∃ k c : K, N = C k*X^2+C c*A^2 := by
  have resonance (W : Polynomial K) (hw : (theta 2 1 A W).natDegree ≤ A.natDegree+2)
      (hn : 2 < W.natDegree) : W.natDegree = 2*A.natDegree := by
    by_contra h
    have ha' : A ≠ 0 := by intro e; simp [e] at ha
    have hw' : W ≠ 0 := by intro e; simp [e] at hn
    have hd := (theta_degree (m := 2) (n := 1) ha' hw' (by omega)).2
    omega
  have hl (W : Polynomial K) (hW : W.natDegree ≤ 2) (hd : X^2 ∣ W) :
      ∃ k : K, W = C k*X^2 := by
    obtain ⟨u,rfl⟩ := hd
    refine ⟨u.coeff 0,?_⟩
    by_cases hu : u = 0
    · simp [hu]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hW
    rw [← eq_C_of_natDegree_eq_zero (show u.natDegree = 0 by omega),mul_comm]
  by_cases hn : N.natDegree ≤ 2
  · obtain ⟨k,hk⟩ := hl _ hn hv
    exact ⟨k,0,by simp [hk]⟩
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
  obtain ⟨k,hk⟩ := hl _ hd (dvd_sub hv (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    (X_dvd_iff.mpr hz) 2) _))
  exact ⟨k,c,sub_eq_iff_eq_add.mp hk⟩

end J2.GD
