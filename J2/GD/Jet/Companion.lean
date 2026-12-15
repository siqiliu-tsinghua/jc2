module

public import J2.GD.Jet.Shifted

/-! # A companion equation for arbitrary nonconstant Euler sources -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {f g D L : K[X]} {c : K} {m n q : ℕ}

/-- The leading nonzero coefficient of the error normalizes a second
polynomial. Its linear equation still makes sense when the source of the
first equation vanishes after specialization. -/
theorem companion [CharZero K] (h : Jet m n q f g) (hq : 0 < q) (hc : c ≠ 0)
    (hd : D.coeff 0 = 1) (he : theta m n f g = C c*(X^q*D)) :
    ∃ l, l.coeff 0 = 1 ∧ (q:K[X])*(f*l)-theta m 1 f l = (q:K[X])*(D*g^(n-1)) ∧
      q+l.natDegree ≤ max (m*f.natDegree) (n*g.natDegree) := by
  let b := C ((q:K)/c)*(f^m-g^n)
  have hb : (q:K[X])*(g^n-f^m) = C (-c)*b := by
    rw [show b = _ from rfl,← mul_assoc,← map_mul,neg_mul,mul_div_cancel₀ _ hc,
      map_neg,C_eq_natCast]
    ring
  have ht : X^q ∣ b := dvd_mul_of_dvd_right (by simpa only [neg_sub] using dvd_neg.mpr h.agree) _
  obtain ⟨l,hl⟩ := ht
  rw [hl] at hb
  have hv : (q:K[X])*(f*l)-theta m 1 f l = (q:K[X])*(D*g^(n-1)) := by
    have hh := congrArg (theta m 1 f) hb
    rw [← C_eq_natCast,theta_scale,theta_scale,theta_power _ _ _ h.den,he,
      map_neg,C_eq_natCast] at hh
    have hs := shifted_factor m 1 q f l
    rw [shifted,one_mul] at hs
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero q X_ne_zero))
    linear_combination -hh+C c*hs
  have h₀ : l.coeff 0 = 1 := by
    have hu := congrArg (eval 0) hv
    rw [coeff_zero_eq_eval_zero] at hd ⊢
    simp [theta_eq,h.value,h.base,hd] at hu
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') (hu.trans (mul_one _).symm)
  have hh : b.natDegree ≤ max (m*f.natDegree) (n*g.natDegree) := by
    refine (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans ?_)
    rw [natDegree_pow,natDegree_pow]
  rw [hl,natDegree_X_pow_mul _ (show l ≠ 0 by intro hz; simp [hz] at h₀),add_comm] at hh
  exact ⟨l,h₀,hv,hh⟩

end J2.GD
