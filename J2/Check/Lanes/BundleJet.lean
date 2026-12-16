module

public import J2.Check.Lanes.Bundle
public import J2.Good.Specialize

/-! # Fractional-power rows in grouped byte tables -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes.Bundle
open Polynomial

def jetRow (d m n : ℕ) (F G : ℕ → Bundle) (i : ℕ) : Bundle :=
  if i = 0 then G 0 - 1 else
    total (fun j => if d ≤ j then 0 else
      form (.int (((m:ℤ)+n)*(j+1)-n*i))*F (j+1)*G (i-(j+1))) i -
      form (.int ((n:ℤ)*i))*G i

def jetTest (p d m n q : ℕ) (F G : ℕ → Bundle) :=
  (List.range q).all fun i => test p (jetRow d m n F G i)

variable {K : Type*} [Field K] {p d m n q : ℕ} {f g : Polynomial K}
  {F G : ℕ → Bundle} {e : Form.Env K} [CharP K p]

/-- Checking the first q Euler equations also checks every coefficient below q
as long as the denominator and those positive indices are units. -/
theorem jet (h : Good.Segment m n q f g) (hn : 0 < n) (hp : n < p)
    (hq : q ≤ p) (hp' : p ≤ 256) (hd : f.natDegree ≤ d)
    (hf : ∀ i ≤ d, eval e (F i) = f.coeff i)
    (ht : jetTest p d m n q F G = true) (i : ℕ) (hi : i < q) :
    eval e (G i) = g.coeff i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hz := verified e (hn.trans hp) hp'
      (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
    rw [jetRow] at hz
    split at hz
    next he =>
      rw [he,h.g0]
      rw [eval_sub,eval_ofNat,Nat.cast_one,sub_eq_zero] at hz
      exact hz
    next he =>
      rw [eval_sub,eval_total,eval_mul,eval_form,Form.eval_int] at hz
      push_cast at hz
      have hg := X_pow_dvd_iff.mp h.gap i hi
      rw [GD.theta_recurrence m n g (by rw [← coeff_zero_eq_eval_zero,h.f0])] at hg
      have ht' : (∑ j ∈ Finset.range i, eval e (if d ≤ j then 0 else
          form (.int (((m:ℤ)+n)*(j+1)-n*i))*F (j+1)*G (i-(j+1)))) =
          ∑ j ∈ Finset.range i, (((m:K)+n)*(j+1) - n*i)*f.coeff (j+1)*g.coeff (i-(j+1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        split
        · rw [eval_ofNat,Nat.cast_zero,coeff_eq_zero_of_natDegree_lt
            (show f.natDegree < j+1 by omega),mul_zero,zero_mul]
        · rw [eval_mul,eval_mul,eval_form,Form.eval_int,hf _ (by omega),ih _ (by omega) (by omega)]
          push_cast
          rfl
      rw [ht',sub_eq_zero] at hz
      exact mul_left_cancel₀ (mul_ne_zero (Good.natCast_nonzero hn hp)
        (Good.natCast_nonzero (by omega) (hi.trans_le hq))) (hz.symm.trans (sub_eq_zero.mp hg))

end J2.Check.Lanes.Bundle
