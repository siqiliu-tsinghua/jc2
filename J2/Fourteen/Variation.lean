module

public import J2.GD.Positive.Theta

/-! # The first homogeneous variation up to addition of the small output -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N W f g L : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

structure Terminal (A B : K[X]) (κ : K) : Prop where
  da : A.natDegree = 12
  db : B.natDegree = 15
  za : X ∣ A
  zb : X ∣ B
  ne : κ ≠ 0
  eqn : 5*derivative A*B-4*A*derivative B = C κ*X

def Variation (m : ℕ) (A B p q : K[X]) :=
  ((m:K[X])-5)*p*derivative B-5*derivative p*B+
    4*A*derivative q-((m:K[X])-4)*derivative A*q = 0

def Second (A B p q S T : K[X]) :=
  2*S*derivative B-5*derivative S*B+4*A*derivative T-3*derivative A*T+
    3*p*derivative q-4*derivative p*q = 0

theorem Terminal.parameter (h : Terminal A B κ)
    (hp : X ∣ p) (hq : X ∣ q) (he : Variation m A B p q) :
    ∃ N : K[X], X^2 ∣ N ∧ 5*B*p-4*A*q = C κ*N ∧
      theta m 4 A N = (m:K[X])*(X^2*p) := by
  have hd : X^2 ∣ 5*B*p-4*A*q := by
    rw [sq]
    exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right h.zb _) hp)
      (mul_dvd_mul (dvd_mul_of_dvd_right h.za _) hq)
  let D := 5*B*p-4*A*q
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
  linear_combination -((m:K[X])*X*derivative A)*hn + 4*X*A*hd'
    + ((m:K[X])*X*p)*h.eqn + 4*X*A*he

variable [CharZero K]

theorem Terminal.unique (h : Terminal A B κ)
    (hp : X ∣ p) (hq : X ∣ q) (he : Variation 8 A B p q) (hl : p.natDegree < 12) :
    p = 0 ∧ ∃ c : K, q = C c*A := by
  obtain ⟨N,hn,hd,hθ⟩ := h.parameter hp hq he
  have ha : A ≠ 0 := ne_zero_of_natDegree_gt (by rw [h.da]; decide : 0 < A.natDegree)
  have hA : (A^2).coeff 24 ≠ 0 := by
    rw [show 24 = (A^2).natDegree by rw [natDegree_pow,h.da],coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ ha)
  let b := N.coeff 24 / (A^2).coeff 24
  let Y := N-C b*A^2
  have hy : X^2 ∣ Y := dvd_sub hn (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h.za 2) _)
  have hy₀ : Y.coeff 24 = 0 := by rw [show Y = _ from rfl,coeff_sub,coeff_C_mul,
    show b = _ from rfl,div_mul_cancel₀ _ hA,sub_self]
  have hθ' : theta 8 4 A Y = (8:K[X])*(X^2*p) := by
    rw [show Y = _ from rfl,theta_sub,theta_scale,hθ,show theta 8 4 A (A^2) = 0 by
      rw [theta_eq,derivative_pow]; norm_num [map_ofNat]; ring]
    push_cast
    ring
  have hz : Y = 0 := by
    by_contra hn'
    have hv := natDegree_le_of_dvd hy hn'
    rw [natDegree_X_pow] at hv
    have hh : 8*A.natDegree ≠ 4*Y.natDegree := by
      intro he'
      rw [h.da] at he'
      rw [show 24 = Y.natDegree by omega,coeff_natDegree] at hy₀
      exact leadingCoeff_ne_zero.mpr hn' hy₀
    have hw := (theta_degree ha hn' hh).2
    rw [hθ',natDegree_mul (by norm_num : (8:K[X]) ≠ 0) (by
      intro hn
      exact (theta_degree ha hn' hh).1 (by rw [hθ',hn,mul_zero])),
      natDegree_ofNat,h.da] at hw
    have hd' := natDegree_mul_le (p := (X:K[X])^2) (q := p)
    rw [natDegree_X_pow] at hd'
    omega
  have hp' : p = 0 := by
    rw [hz,theta_eq] at hθ'
    simpa [X_ne_zero] using hθ'.symm
  refine ⟨hp',-(κ*b)/4,?_⟩
  have hd' := sub_eq_zero.mp hz
  change N = C b*A^2 at hd'
  rw [hd',hp'] at hd
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K[X]) ≠ 0) ha)
  have hc : 4*C (-(κ*b)/4) = -C κ*C b := by
    rw [← map_ofNat C (n := 4),← map_mul,show 4*(-(κ*b)/4) = -(κ*b) by ring,map_neg,map_mul,neg_mul]
  linear_combination -hd-A^2*hc

end J2.Fourteen
