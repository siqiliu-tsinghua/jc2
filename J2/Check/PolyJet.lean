module

public import J2.Check.ScaledJet

/-! # Modular verification of jets with polynomial input coefficients -/

@[expose] public section
namespace J2.Check

def polyJetTest (p m n q : ℕ) (F G : ℕ → Sum) : Bool :=
  (List.range q).all fun i => modZero p (scaledRow m n F G i)

variable {K : Type*} [Field K] {σ : ℕ → K} {p m n q : ℕ} {f g : Polynomial K}
    {F G : ℕ → Sum}

theorem eval_poly_jet [CharP K p] (h : Good.Segment m n q f g) (hn : 0 < n) (hp : n < p)
    (hq : q ≤ p) (hf : ∀ j, eval σ (F j) = f.coeff j) (hg : G 0 = [(1,1)])
    (ht : polyJetTest p m n q F G = true) (i : ℕ) (hi : i < q) :
    eval σ (G i) = g.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · simp [hz,hg,eval,value_one,h.g0]
    have he := eval_modZero (σ := σ) (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
    rw [scaledRow,eval_add,eval_range,eval_times,value_one] at he
    have hv := Polynomial.X_pow_dvd_iff.mp h.gap i hi
    rw [GD.theta_recurrence m n g (by rw [← Polynomial.coeff_zero_eq_eval_zero,h.f0])] at hv
    have hx (j : ℕ) (hj : j ∈ Finset.range i) :
        eval σ (times (1,((m:ℤ)+n)*(j+1)-n*i) (mul (F (j+1)) (G (i-(j+1))))) =
          (((m:K)+n)*(j+1)-n*i)*f.coeff (j+1)*g.coeff (i-(j+1)) := by
      have := Finset.mem_range.mp hj
      rw [eval_times,value_one,eval_mul,hf,ih _ (by omega) (by omega)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hx] at he
    push_cast at he
    apply mul_left_cancel₀ (mul_ne_zero (Good.natCast_nonzero hn hp)
      (Good.natCast_nonzero (by omega) (hi.trans_le hq)) : (n:K)*i ≠ 0)
    linear_combination hv - he

end J2.Check
