module

public import J2.SevenTen.Convolution
public import J2.SevenTen.Powers
public import J2.SevenTen.Eleven

/-! # Interpreting the five fractional-power tables -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Check Check.Lanes Polynomial

variable {K : Type*} [Field K] {f k : K[X]} {m n : ℕ}

structure Root (f k : K[X]) : Prop where
  degree : f.natDegree = 7
  unit : f.coeff 1 = 5
  segment : Good.Segment 1 5 36 f k

theorem Root.raised (h : Root f k) (hm : 0 < m) (hn : n ≤ 36) :
    Good.Segment m 5 n f (k^m) := by
  refine ⟨h.segment.f0,by rw [coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,h.segment.g0,one_pow],?_⟩
  have he : GD.theta m 5 f (k^m) =
      (m:K[X])*k^(m-1)*GD.theta 1 5 f k := by
    have hk : k^m = k^(m-1)*k := by rw [← pow_succ,Nat.sub_add_cancel hm]
    rw [GD.theta_eq,GD.theta_eq,derivative_pow,C_eq_natCast,hk]
    push_cast
    ring
  rw [he]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow X hn).trans h.segment.gap) _

theorem Root.square (h : Root f k) : Good.Segment 10 5 15 f (f^2) := by
  refine ⟨h.segment.f0,by rw [coeff_zero_eq_eval_zero,eval_pow,
    ← coeff_zero_eq_eval_zero,h.segment.f0,one_pow],?_⟩
  rw [show GD.theta 10 5 f (f^2) = 0 by
    rw [GD.theta_eq,derivative_pow,C_eq_natCast]
    norm_num
    ring]
  exact dvd_zero _

theorem empty (e : Form.Env K) : Bundle.eval e (.row []) = 0 := by
  have h := Bundle.row_ok e []
  change Tagged.Total _ _ _ [] _ at h
  generalize Bundle.eval e (Bundle.row []) = a at *
  cases h
  rfl

variable [CharP K 73] (h : Root f k)
include h

theorem Root.readK : Reads (env f) 0 20 K1 k := by
  intro i hi
  have he := h.raised (by decide : 0 < 1) (by decide : 20 ≤ 36)
  rw [pow_one] at he
  exact checked (G := K1) K1_test he h.degree (by simp [h.unit]) (by decide) hi

theorem Root.readK2 : Reads (env f) 0 5 K2 (k^2) := by
  intro i hi
  exact checked (G := K2) K2_test (h.raised (by decide) (by decide)) h.degree
    (by simp [h.unit]) (by decide) hi

theorem Root.readE : Reads (env f) 16 36 E (Formal.high 16 (k^11)) := by
  apply Reads.high
  intro i hi
  exact checked (G := E) E_test (h.raised (by decide) (by decide)) h.degree
    (by simp [h.unit]) (by decide) hi

theorem Root.readF2 : Reads (env f) 0 20 F2 (f^2) := by
  intro i hi
  by_cases hc : i < 15
  · exact checked (G := F2) F2_test h.square h.degree (by simp [h.unit]) (by decide) hc
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,h.degree]; omega)]
  have hz : F2 i = [] := by interval_cases i <;> rfl
  rw [takeRow,ite_eq_right (by omega),hz,empty]

end J2.SevenTen.Certificate
