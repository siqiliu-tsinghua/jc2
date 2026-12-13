module

public import J2.Eleven.Variation
public import J2.Eleven.Obstruction

/-! # A particular solution of the second inhomogeneous variation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open GD

def particular (a : Polynomial K) (n : ℕ) : Polynomial K :=
  3*X^2*derivative (derivative a)-(n:Polynomial K)*X*derivative a+(n:Polynomial K)*a

def Second (A B p q S T : Polynomial K) : Prop :=
  S*derivative B-4*derivative S*B+3*A*derivative T-2*derivative A*T +
    2*p*derivative q-3*derivative p*q = 0

theorem Angle.remainder (h : Angle A B κ)
    (hp : p = C k*(X*derivative A-A))
    (hq : 3*q = C k*(3*X*derivative B-4*B)+C c*A)
    (he : Second A B p q S T) :
    Variation 5 A B (6*S-C k^2*particular A 2)
      (6*T-2*C c*p-C k^2*particular B 4) := by
  have h₁ := congrArg derivative h.eqn
  have h₂ := congrArg derivative h₁
  have hd := congrArg derivative hq
  unfold Second at he
  rw [hp] at he
  rw [hp]
  unfold Variation particular
  push_cast
  simp only [derivative_mul,map_sub,map_add,derivative_C,derivative_X,derivative_ofNat,
    map_zero,derivative_one,sq] at h₁ h₂ hd he ⊢
  linear_combination 6*he-4*C k*(X*derivative A-A)*hd +
    6*C k*X*derivative (derivative A)*hq +
    3*C k^2*X^2*h₂-2*C k^2*X*h₁+2*C k^2*h.eqn

theorem particular_zero (ha : A.coeff 0 = 0) :
    (particular A m).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero] at *
  simp [particular,ha]

theorem particular_le (A : Polynomial K) (m : ℕ) :
    (particular A m).natDegree ≤ A.natDegree := by
  rw [show particular A m = 3*GD.radial (GD.radial A)-((m:Polynomial K)+3)*GD.radial A+
      (m:Polynomial K)*A by
    rw [particular,GD.radial,GD.radial,derivative_mul,derivative_X]; ring]
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · rw [← map_ofNat C (n := 3)]
      exact (natDegree_C_mul_le ..).trans ((GD.radial_le ..).trans (GD.radial_le ..))
    · rw [← map_natCast C,← map_ofNat C (n := 3),← map_add]
      exact (natDegree_C_mul_le ..).trans (GD.radial_le ..)
  · rw [← map_natCast C]
    exact natDegree_C_mul_le ..

variable {D E : Polynomial K} {e : K} [CharZero K]

theorem Angle.second (h : Angle A B κ)
    (hp : p = C k*(X*derivative A-A)) (hq : 3*q = C k*(3*X*derivative B-4*B)+C c*A)
    (he : Second A B p q S T) (hs : S.coeff 0 = 0) (ht : T.coeff 0 = 0)
    (hd : S.natDegree ≤ 9) :
    ∃ U : Polynomial K, U.natDegree ≤ 13 ∧
      5*(6*S-C k^2*particular A 2) = (5*X*derivative A-6*A)*U-3*X*A*derivative U := by
  refine h.quadratic ?_ ?_ (h.remainder hp hq he) ?_
  · simp [hs,particular_zero h.za]
  · have hz : p.coeff 0 = 0 := by
      rw [hp,coeff_zero_eq_eval_zero]
      simp [← coeff_zero_eq_eval_zero,h.za]
    simp [ht,hz,particular_zero h.zb]
  · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
    · rw [← map_ofNat C (n := 6)]
      exact (natDegree_C_mul_le ..).trans hd
    rw [← map_pow]
    exact (natDegree_C_mul_le ..).trans ((particular_le ..).trans h.da.le)

omit [CharZero K] in
theorem compare_second (hp : p = C k*(X*derivative A-A))
    (hs : 5*(6*S-C k^2*particular A 2) = (5*X*derivative A-6*A)*U-3*X*A*derivative U)
    (hd : D = p+C e*derivative A)
    (he : 2*E = 2*S+2*C e*derivative p+2*C b*derivative A+C e^2*derivative (derivative A)) :
    constraint A U (6*k^2) (6*k*e) (6*e^2) (6*b) = 60*(3*A*E-D^2) := by
  rw [hd,hp]
  rw [hp,derivative_C_mul,map_sub,derivative_mul,derivative_X] at he
  simp only [constraint,particular,map_mul,map_pow,map_ofNat] at hs ⊢
  push_cast at hs
  linear_combination -6*A*hs-90*A*he

end J2.Eleven
