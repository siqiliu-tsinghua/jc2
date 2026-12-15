module

public import J2.ElevenFive.Cancellation
public import J2.GD.IntegralVariation

/-! # Removing the integral resonance of the second vector field -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}

structure Flow (A p N Z W : K[X]) (c d : K) : Prop where
  da : A.natDegree = 12
  dp : p.natDegree ≤ 12
  top : p.coeff 12 ≠ 0
  dn : N.natDegree ≤ 28
  dz : Z.natDegree ≤ 15
  dw : W.natDegree ≤ 28
  yn : X^3 ∣ N
  yz : X^2 ∣ Z
  yw : X^2 ∣ W
  first : theta 7 3 A N = 7*(X^3*p)
  center : Z + A*W = (N+2*C c*X^2)*p + C c^2*X^2*derivative A
  low : (X^2*variance A p c d - 3*theta 3 1 A Z).natDegree ≤ 19

variable [CharZero K]

theorem first_bound (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12)
    (he : theta 7 3 A N = 7*(X^3*p)) : N.natDegree ≤ 28 := by
  by_contra! hh
  have ht := (theta_degree (m := 7) (n := 3)
    (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree))
    (ne_zero_of_natDegree_gt (by omega : 0 < N.natDegree)) (by omega)).2
  rw [he,← map_ofNat C (n := 7)] at ht
  have := scalar_le 7 (prod_le (natDegree_X_pow (R := K) 3).le hp)
  change (C (7:K) * (X^3*p)).natDegree = _ at ht
  omega

theorem second_bound (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12)
    (hz : (X^2*variance A p c d-3*theta 3 1 A Z).natDegree ≤ 19) :
    ∃ e : K, (Z-C e*A^3).natDegree ≤ 15 := by
  apply integral_part (by omega) (by decide)
  have ht := prod_le (natDegree_X_pow (R := K) 2).le (variance_le ha hp c d)
  have hd := diff_le ht (hz.trans (by decide : 19 ≤ 2+25))
  rw [sub_sub_cancel,← map_ofNat C (n := 3),natDegree_C_mul (by norm_num : (3:K) ≠ 0)] at hd
  omega

omit [CharZero K] in
theorem weight_bound {W : K[X]} (ha : A.natDegree = 12) (hp : p.natDegree ≤ 12)
    (hn : N.natDegree ≤ 28) (hz : Z.natDegree ≤ 15)
    (he : Z+A*W = (N+2*C c*X^2)*p+C c^2*X^2*derivative A) : W.natDegree ≤ 28 := by
  by_cases hw : W = 0
  · simp [hw]
  have ht : (A*W).natDegree ≤ 40 := by
    rw [eq_sub_of_add_eq' he]
    apply diff_le _ (hz.trans (by decide))
    apply sum_le
    · have hu : (2*C c*X^2).natDegree ≤ 28 := by
        rw [← map_ofNat C (n := 2),← map_mul]
        exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; decide)
      exact prod_le (sum_le hn hu) hp
    rw [← map_pow]
    exact (prod_le (scalar_le _ (natDegree_X_pow (R := K) 2).le)
      (natDegree_derivative_le A)).trans (by omega)
  rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)) hw] at ht
  omega

theorem Angle.flow_given {E W : K[X]} (h : Angle A B κ) (hu : X ∣ U)
    (hv : 7*X*V = X*derivative U+2*U) (h₁ : p = U*derivative A-3*V*A)
    (hs : X*(2*S-(U*derivative p-2*V*p)) = 2*X*derivative A*W-A*(X*derivative W+2*W))
    (hd : p.natDegree ≤ 12) (hn : p.coeff 12 ≠ 0)
    (he : 2*E = 2*S + 2*C c*derivative p + 2*C d*derivative A +
      C c^2*derivative (derivative A))
    (hw : (3*A*E-(p+C c*derivative A)^2).natDegree ≤ 16) :
    ∃ r Z, Flow A p (X^2*U) Z (X^2*W+C r*A^2) c d := by
  have hfirst : theta 7 3 A (X^2*U) = 7*(X^3*p) := by
    rw [theta_eq,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination -7*X^3*h₁+3*X^2*A*hv
  have dn := first_bound h.da hd hfirst
  have dz : (X^2*variance A p c d-3*theta 3 1 A (centered A p U W c)).natDegree ≤ 19 := by
    rw [cancellation h₁ hv hs he,← map_ofNat C (n := 2),mul_assoc]
    exact scalar_le _ (prod_le (natDegree_X_pow (R := K) 3).le hw)
  obtain ⟨r,hr⟩ := second_bound h.da hd dz
  let Z := centered A p U W c-C r*A^3
  let H := X^2*W+C r*A^2
  have hc : Z + A*H = (X^2*U+2*C c*X^2)*p + C c^2*X^2*derivative A := by
    unfold Z H centered
    ring
  have hy : X^2 ∣ A^2 := pow_dvd_pow_of_dvd h.za 2
  refine ⟨r,Z,h.da,hd,hn,dn,hr,weight_bound h.da hd dn hr hc,?_,?_,?_,hfirst,hc,?_⟩
  · rw [show 3 = 2+1 by decide,pow_succ]
    exact mul_dvd_mul_left _ hu
  · exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right
      (hy.trans (pow_dvd_pow _ (by decide : 2 ≤ 3))) _)
  · exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right hy _)
  have hz : theta 3 1 A (A^3) = 0 := by
    rw [theta_eq,derivative_pow]
    norm_num [map_ofNat]
    ring
  simpa only [Z,theta_sub,theta_scale,hz,mul_zero,sub_zero] using dz

theorem Angle.flow {E : K[X]} (h : Angle A B κ) (hp : X ∣ p) (hq : X^2 ∣ q) (ht : X ∣ T)
    (hd : p.natDegree ≤ 12) (hn : p.coeff 12 ≠ 0)
    (hl : Variation 7 A B p q) (hh : Second A B p q S T)
    (he : 2*E = 2*S + 2*C c*derivative p + 2*C d*derivative A +
      C c^2*derivative (derivative A))
    (hw : (3*A*E-(p+C c*derivative A)^2).natDegree ≤ 16) :
    ∃ N Z H, Flow A p N Z H c d := by
  obtain ⟨U,V,hu,hv,h₁,h₂⟩ := h.first hp hq hl
  obtain ⟨W,hs⟩ := h.second hh hl hu hq ht h₁ h₂
  obtain ⟨r,Z,hZ⟩ := h.flow_given hu hv h₁ hs hd hn he hw
  exact ⟨_,Z,_,hZ⟩

end J2.ElevenFive
