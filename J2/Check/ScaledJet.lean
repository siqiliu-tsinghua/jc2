module

public import J2.Check.Jet
public import J2.Check.Labels

/-! # Exact sparse certificates for scaled Gelfand–Dickey jets -/

@[expose] public section
noncomputable section
namespace J2.Check

/-- Encode the input coefficients after the substitution X ↦ t X. -/
def scaledBase (t d i : ℕ) : Sum :=
  if i ≤ d then [(label i,(t:ℤ)^i)] else []

def scaledRow (m n : ℕ) (F G : ℕ → Sum) (i : ℕ) : Sum :=
  add (foldSums ((List.range i).map fun (j : ℕ) =>
    times (1,((m:ℤ)+n)*(j+1)-n*i) (mul (F (j+1)) (G (i-(j+1))))))
    (times (1,-(n:ℤ)*i) (G i))

def scaledTest (m n q : ℕ) (F G : ℕ → Sum) : Bool :=
  (List.range q).all fun i => (scaledRow m n F G i).isEmpty

variable {K : Type*} [Field K] {σ : ℕ → K} {f g : Polynomial K}
    {m n q d t : ℕ} {F G : ℕ → Sum}

theorem scaled_base (hd : f.natDegree ≤ d) (h : d < 512) (t i : ℕ) :
    eval (fun x => f.coeff (decode x)) (scaledBase t d i) = (t:K)^i*f.coeff i := by
  rw [scaledBase]
  split
  next hi =>
    rw [eval,value_label (fun j => f.coeff j) (by omega),eval,add_zero]
    push_cast
    rfl
  next hi =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),mul_zero]
    rfl

/-- Every proposed integer polynomial is checked against the Euler
recurrence over the original field, with its scale retained explicitly. -/
theorem scaled_eval [CharZero K] (h : GD.Jet m n q f g) (hn : 0 < n)
    (hf : ∀ j, eval σ (F j) = (t:K)^j*f.coeff j) (hg : G 0 = [(1,1)])
    (ht : scaledTest m n q F G = true) (i : ℕ) (hi : i < q) :
    eval σ (G i) = (t:K)^i*g.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h₀ : i = 0
    · simp [h₀,hg,eval,value_one,Polynomial.coeff_zero_eq_eval_zero,h.value]
    have he := congrArg (eval σ) (List.isEmpty_iff.mp
      (List.all_eq_true.mp ht i (List.mem_range.mpr hi)))
    rw [scaledRow,eval_add,eval_range σ,eval_times,value_one,eval] at he
    have hx (j : ℕ) (hj : j ∈ Finset.range i) :
        eval σ (times (1,((m:ℤ)+n)*(j+1)-n*i) (mul (F (j+1)) (G (i-(j+1))))) =
          (t:K)^i*((((m:K)+n)*(j+1)-n*i)*f.coeff (j+1)*g.coeff (i-(j+1))) := by
      have := Finset.mem_range.mp hj
      rw [eval_times,value_one,eval_mul,hf,ih _ (by omega) (by omega)]
      push_cast
      rw [show (t:K)^i = (t:K)^(j+1)*t^(i-(j+1)) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      ring
    rw [Finset.sum_congr rfl hx,← Finset.mul_sum,← h.recurrence i hi] at he
    push_cast at he
    apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr h₀) :
      (n:K)*i ≠ 0)
    linear_combination -he

end J2.Check
