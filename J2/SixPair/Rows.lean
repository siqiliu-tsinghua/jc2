module

public import J2.SixPair.Contract
public import J2.Good.IntegralJet
public import J2.GD.TerminalValue

/-! # The seventh coefficient and the leading difference have a common scale -/

@[expose] public section
noncomputable section
namespace J2.SixPair
open Polynomial Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {a b : K} {i j k m n p : ℕ}
local notation "L" => Good.linear
variable [CharP K 29]

theorem frob (a : K) : L a^29 = 1+C (a^29)*X^29 := by
  rw [Good.linear,add_pow_char,one_pow,mul_pow,map_pow]

theorem diff : ((L a^11*L b)^3-(L a^2*L b^16)^2).coeff 29 = (a-b)^29 := by
  have he : (L a^11*L b)^3-(L a^2*L b^16)^2 =
      L a^4*L b^3*(L a^29-L b^29) := by ring
  rw [he,frob,frob,add_sub_add_left_eq_sub,← sub_mul,← map_sub,← sub_pow_char,
    ← mul_assoc,coeff_mul_X_pow,coeff_mul_C,coeff_zero_eq_eval_zero]
  simp [Good.linear]

set_option maxHeartbeats 700000 in
theorem seventh : (L a^20*L b^15).coeff 7 = 3*(a-b)^7 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (L a^20).coeff i*(L b^15).coeff j)]
  norm_num [Finset.sum_range_succ,ElevenFive.coeff_linear,Nat.choose]
  have hh : (29:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 29
  linear_combination
    (222*b^7+3451*a*b^6+19677*a^2*b^5+53655*a^3*b^4+76020*a^4*b^3+
      56133*a^5*b^2+20049*a^6*b+2673*a^7)*hh

theorem ratio (ht : GD.Agree 8 (l*(L a^11*L b)) (L a^2*L b^16)) :
    l.coeff 7 = 3*(a-b)^7 := by
  have hu : GD.Agree 8 ((L a^20*L b^15)*(L a^11*L b)) (L a^2*L b^16) := by
    rw [GD.Agree,show L a^20*L b^15*(L a^11*L b) = L a^29*(L a^2*L b^16) by ring,
      frob,add_mul,one_mul,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by decide)) _) _
  have hh := ht.trans hu.symm
  rw [GD.Agree,← sub_mul,mul_comm,GD.xpow_cancel (by simp [Good.linear])] at hh
  exact (GD.Agree.coeff hh (by decide : 7 < 8)).trans seventh

theorem Special.original [IsAlgClosed K] {u : K[X]} (h : Special f g l)
    (hz : f.coeff 1 = 0) (ht : GD.Agree 8 (u*f) g) :
    ∃ t : K, t ≠ 0 ∧ (f^3-g^2).coeff 29 = t^29 ∧ u.coeff 7 = 3*t^7 := by
  obtain ⟨a,b,hn,rfl,rfl⟩ := h.split hz
  exact ⟨a-b,sub_ne_zero.mpr hn,diff,ratio ht⟩

end J2.SixPair
