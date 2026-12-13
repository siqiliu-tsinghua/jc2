module

public import J2.GD.Jet.Basic
public import J2.GD.Positive.Character
public import J2.Univariate.Valuation

/-! # Truncated fractional powers are characterized by a linear recurrence -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] {m n q : ℕ} {f g h : Polynomial K}

theorem xpow_cancel (hf : f.eval 0 ≠ 0) : X^q ∣ f*g ↔ X^q ∣ g := by
  refine ⟨fun hd => ?_,fun hd => dvd_mul_of_dvd_right hd _⟩
  by_cases hg : g = 0
  · rw [hg]; exact dvd_zero _
  have hh := xt_mul (show f ≠ 0 from fun h => hf (by rw [h,eval_zero])) hg hd
  rw [xt_zero hf,zero_add] at hh
  exact dvd_of_xt hh

theorem radial_dvd (h : X^q ∣ f) : X^q ∣ radial f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [radial_coeff,X_pow_dvd_iff.mp h i hi,mul_zero]

theorem theta_dvd (hd : X^q ∣ g) : X^q ∣ theta m n f g :=
  dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (radial_dvd hd) _) _)

theorem theta_recurrence (m n : ℕ) (g : Polynomial K) (hf : f.eval 0 = 1) (i : ℕ) :
    (theta m n f g).coeff i =
      (∑ j ∈ Finset.range i, (((m:K)+n)*(j+1) - n*i)*f.coeff (j+1)*g.coeff (i-(j+1))) -
        (n:K)*i*g.coeff i := by
  rw [theta_sum,Finset.sum_range_succ',Nat.cast_zero,coeff_zero_eq_eval_zero,hf,
    Nat.sub_zero,mul_zero,zero_sub,mul_one,neg_mul,sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Nat.cast_sub (Finset.mem_range.mp hj),Nat.cast_succ]
  ring

variable [CharZero K]

theorem theta_dvd_iff (hf : f.eval 0 = 1) (hg : g.eval 0 = 0) (hn : 0 < n) :
    X^q ∣ theta m n f g ↔ X^q ∣ g := by
  refine ⟨fun hd => X_pow_dvd_iff.mpr ?_,theta_dvd⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hz : i = 0
    · rw [hz,coeff_zero_eq_eval_zero,hg]
    have ht := X_pow_dvd_iff.mp hd i hi
    rw [theta_recurrence m n g hf,Finset.sum_eq_zero,zero_sub,neg_eq_zero] at ht
    · exact (mul_eq_zero.mp ht).resolve_left
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hz))
    intro j _
    rw [ih _ (by omega) (by omega),mul_zero]

theorem jet_iff (hn : 0 < n) (hf : f.eval 0 = 1) (hg : g.eval 0 = 1) :
    Jet m n q f g ↔ X^q ∣ theta m n f g := by
  have hd := theta_dvd_iff (m := m) (q := q) hf
    (show (g^n-f^m).eval 0 = 0 by rw [eval_sub,eval_pow,eval_pow,hg,hf,one_pow,one_pow,sub_self])
    (show 0 < 1 by decide)
  rw [theta_power _ _ _ hn,xpow_cancel (by rw [eval_pow,hg,one_pow]; exact one_ne_zero)] at hd
  exact ⟨fun h => hd.mpr h.agree,fun h => ⟨hn,hf,hg,hd.mp h⟩⟩

theorem Jet.theta_eq (h : Jet m n q f g) : X^q ∣ theta m n f g :=
  (jet_iff h.den h.base h.value).mp h

theorem Jet.recurrence (h : Jet m n q f g) (i : ℕ) (hi : i < q) :
    (n:K)*i*g.coeff i =
      ∑ j ∈ Finset.range i, (((m:K)+n)*(j+1) - n*i)*f.coeff (j+1)*g.coeff (i-(j+1)) := by
  have hh := X_pow_dvd_iff.mp h.theta_eq i hi
  rw [theta_recurrence m n g h.base,sub_eq_zero] at hh
  exact hh.symm

theorem Jet.compare (hg : Jet m n q f g) (hh : h.eval 0 = 1) :
    Jet m n q f h ↔ X^q ∣ h-g := by
  have hd := theta_dvd_iff (m := m) (q := q) hg.base
    (show (h-g).eval 0 = 0 by rw [eval_sub,hh,hg.value,sub_self]) hg.den
  rw [theta_sub] at hd
  rw [jet_iff hg.den hg.base hh,← hd]
  exact ⟨fun he => dvd_sub he hg.theta_eq,fun he => by
    simpa using dvd_add he hg.theta_eq⟩

theorem Jet.unique (hg : Jet m n q f g) (hh : Jet m n q f h) (i : ℕ) (hi : i < q) :
    g.coeff i = h.coeff i :=
  sub_eq_zero.mp (by rw [← coeff_sub]; exact X_pow_dvd_iff.mp ((hh.compare hg.value).mp hg) i hi)

end J2.GD
