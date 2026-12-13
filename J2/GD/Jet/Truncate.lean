module

public import J2.GD.Jet.Theta

/-! # Polynomial representatives of prescribed fractional jets -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.GD

variable {K : Type*} [Field K] [CharZero K] {m n q : ℕ} {f g : Polynomial K}

theorem jet_truncate (m : ℕ) (hn : 0 < n) (hq : 0 < q) (hf : f.eval 0 = 1) :
    ∃ g, Jet m n q f g ∧ g.natDegree < q := by
  obtain ⟨p,hp⟩ := jet_exists m q hn hf
  let g := p %ₘ X^q
  have hx : (X:Polynomial K)^q ≠ 1 := by
    intro h
    have he := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at he
    omega
  have hd : X^q ∣ p-g := by
    refine ⟨p /ₘ X^q,?_⟩
    exact sub_eq_iff_eq_add'.mpr (modByMonic_add_div p (X^q)).symm
  have hg := X_pow_dvd_iff.mp hd 0 hq
  rw [coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,hp.value,
    sub_eq_zero,eq_comm] at hg
  exact ⟨g,(hp.compare hg).mpr (by rw [← neg_sub]; exact dvd_neg.mpr hd),
    by simpa [g] using natDegree_modByMonic_lt p (monic_X_pow q) hx⟩

omit [CharZero K] in
theorem theta_X_pow (m n : ℕ) (f : Polynomial K) (q : ℕ) :
    theta m n f (X^q) = X^q*((m:Polynomial K)*radial f-(n:Polynomial K)*(q:Polynomial K)*f) := by
  have hq : radial (X^q:Polynomial K) = (q:Polynomial K)*X^q := by
    ext i
    rw [radial_coeff,coeff_natCast_mul,coeff_X_pow]
    split <;> simp_all
  rw [theta,hq]
  ring

end J2.GD
