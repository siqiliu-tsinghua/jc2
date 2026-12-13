module

public import J2.GD.Positive.Theta
public import J2.Univariate.ClockRoots

/-! # Solving the two linearized equations at an elevenfold corner -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open GD

structure Angle (A B : Polynomial K) (κ : K) : Prop where
  da : A.natDegree = 9
  db : B.natDegree = 12
  za : A.coeff 0 = 0
  zb : B.coeff 0 = 0
  ne : κ ≠ 0
  eqn : 4*derivative A*B-3*A*derivative B = C κ*X

def Variation (m : ℕ) (A B p q : Polynomial K) : Prop :=
  ((m:Polynomial K)-4)*p*derivative B-4*derivative p*B +
    3*A*derivative q-((m:Polynomial K)-3)*derivative A*q = 0

theorem Angle.parameter (h : Angle A B κ) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (he : Variation m A B p q) :
    ∃ N : Polynomial K, X^2 ∣ N ∧ 4*B*p-3*A*q = C κ*N ∧
      theta m 3 A N = (m:Polynomial K)* (X^2*p) := by
  let D := 4*B*p-3*A*q
  have hd : X^2 ∣ D := by
    have hd' (a b : Polynomial K) (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0) (c : Polynomial K) :
        X^2 ∣ c*a*b := by
      rw [sq,mul_assoc]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr ha) (X_dvd_iff.mpr hb)) _
    exact dvd_sub (hd' _ _ h.zb hp _) (hd' _ _ h.za hq _)
  let N := C κ⁻¹*D
  have hn : D = C κ*N := by
    rw [show N = _ from rfl,← mul_assoc,← map_mul,mul_inv_cancel₀ h.ne,map_one,one_mul]
  refine ⟨N,dvd_mul_of_dvd_right hd _,hn,?_⟩
  unfold Variation at he
  have hd' := congrArg derivative hn
  simp only [D,map_sub,derivative_mul,derivative_ofNat,derivative_C] at hd'
  unfold D at hn
  rw [theta_eq]
  push_cast
  apply mul_left_cancel₀ (C_ne_zero.mpr h.ne)
  linear_combination -((m:Polynomial K)*X*derivative A)*hn + 3*X*A*hd'
    + ((m:Polynomial K)*X*p)*h.eqn + 3*X*A*he

variable [CharZero K]

theorem resonance (ha : A.natDegree = 9) (hp : p.natDegree ≤ 9)
    (he : theta m 3 A N = (m:Polynomial K)*(X^2*p)) (hn : 2 < N.natDegree) : m*9 = 3*N.natDegree := by
  by_contra hl
  have hn' : N ≠ 0 := by intro e; simp [e] at hn
  have ha' : A ≠ 0 := by intro e; simp [e] at ha
  have ht := (theta_degree ha' hn' (by rwa [ha] : m*A.natDegree ≠ 3*N.natDegree)).2
  have hd : ((m:Polynomial K)*(X^2*p)).natDegree ≤ 2+9 := by
    rw [← map_natCast C]
    apply (natDegree_C_mul_le ..).trans
    exact natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow ..).le hp)
  rw [← he,ht,ha] at hd
  omega

theorem trim (ha : A.natDegree = 9) (hz : A.coeff 0 = 0) (hp : p.natDegree ≤ 9)
    (hv : X^2 ∣ N) (he : theta 6 3 A N = (↑(6:ℕ):Polynomial K)*(X^2*p)) :
    ∃ k c : K, N = C k*X^2+C c*A^2 := by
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
  have h := resonance ha hp he (by omega)
  obtain ⟨c,hc⟩ := lower_natDegree (pow_ne_zero 2 ha') hn' (by rw [natDegree_pow,ha]; omega)
    (by omega)
  have hh : theta 6 3 A (N-C c*A^2) = (↑(6:ℕ):Polynomial K)*(X^2*p) := by
    rw [theta_sub,theta_scale,he,theta_eq,derivative_pow]
    push_cast
    rw [map_ofNat]
    ring
  have hd : (N-C c*A^2).natDegree ≤ 2 := by
    by_contra! h'
    have := resonance ha hp hh h'
    omega
  obtain ⟨k,hk⟩ := hl _ hd (dvd_sub hv (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd
    (X_dvd_iff.mpr hz) 2) _))
  exact ⟨k,c,sub_eq_iff_eq_add.mp hk⟩

theorem Angle.linear (h : Angle A B κ) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (he : Variation 6 A B p q) (hd : p.natDegree ≤ 9) :
    ∃ k c : K, p = C k*(X*derivative A-A) ∧
      3*q = C k*(3*X*derivative B-4*B)+C c*A := by
  obtain ⟨N,hN,hn,ht⟩ := h.parameter hp hq he
  obtain ⟨k,c,hc⟩ := trim h.da h.za hd hN ht
  rw [hc] at hn ht
  rw [theta_add,theta_scale,theta_scale,theta_eq,theta_eq,derivative_pow,derivative_pow,
    derivative_X] at ht
  push_cast at ht
  rw [map_ofNat] at ht
  have hh : p = C k*(X*derivative A-A) := by
    apply mul_left_cancel₀ (mul_ne_zero (show (6:Polynomial K) ≠ 0 by norm_num)
      (pow_ne_zero 2 X_ne_zero))
    linear_combination -ht
  refine ⟨k,-κ*c,hh,?_⟩
  have ha : A ≠ 0 := by intro e; have := h.da; simp [e] at this
  apply mul_left_cancel₀ ha
  rw [hh] at hn
  rw [map_mul,map_neg]
  linear_combination -hn+C k*X*h.eqn

theorem Angle.quadratic (h : Angle A B κ) (hp : p.coeff 0 = 0) (hq : q.coeff 0 = 0)
    (he : Variation 5 A B p q) (hd : p.natDegree ≤ 9) :
    ∃ U : Polynomial K, U.natDegree ≤ 13 ∧
      5*p = (5*X*derivative A-6*A)*U-3*X*A*derivative U := by
  obtain ⟨N,hN,_,ht⟩ := h.parameter hp hq he
  have hn : N.natDegree ≤ 15 := by
    by_contra! h'
    have := resonance h.da hd ht (by omega)
    omega
  obtain ⟨U,rfl⟩ := hN
  refine ⟨U,?_,?_⟩
  · by_cases hu : U = 0
    · simp [hu]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hu,natDegree_X_pow] at hn
    omega
  · rw [theta_eq,derivative_mul,derivative_pow,derivative_X] at ht
    push_cast at ht
    rw [map_ofNat] at ht
    apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
    linear_combination -ht

end J2.Eleven
