module

public import J2.Ninefold.Integral

/-! # The first moment of the second base-p digit of multiplicities -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD ClockReduction

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {m n : ι → ℕ} {o : ι}
    {f g : Polynomial K} {L : K}

theorem factors_one (s : Finset ι) (x : ι → K) (m : ι → ℕ) :
    (factors s x m).coeff 1 = -∑ i ∈ s, (m i:K)*x i := by
  have hl (p : Polynomial K) : p.coeff 1 = (derivative p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  induction s using Finset.induction_on with
  | empty => simp [factors,hl]
  | @insert i s hi ih =>
    have he : factors (insert i s) x m = (1-C (x i)*X)^m i*factors s x m := by
      rw [factors,Finset.prod_insert hi]; rfl
    rw [hl] at ih
    rw [he,hl,derivative_mul,derivative_pow,Finset.sum_insert hi]
    simp [factors_zero,ih]
    ring

theorem factors_add (s : Finset ι) (x : ι → K) (m n : ι → ℕ) :
    factors s x (fun i => m i+n i) = factors s x m*factors s x n := by
  simp [factors,pow_add,Finset.prod_mul_distrib]

theorem factors_mul (s : Finset ι) (x : ι → K) (m : ι → ℕ) (p : ℕ) :
    factors s x (fun i => p*m i) = (factors s x m)^p := by
  rw [factors,factors,← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => by rw [Nat.mul_comm,pow_mul])

def digit (m : ι → ℕ) (p : ℕ) (i : ι) := m i/p
def low (m : ι → ℕ) (p : ℕ) (i : ι) := m i%p

theorem factors_split (s : Finset ι) (x : ι → K) (m : ι → ℕ) (p : ℕ) :
    factors s x m = factors s x (low m p)*factors s x (digit m p)^p := by
  rw [← factors_mul,← factors_add]
  congr 1
  funext i
  exact (Nat.mod_add_div _ _).symm

theorem agree_frobenius {p : ℕ} [CharP K p] [Fact p.Prime]
    (h : Agree (2*p) (f^p) (g^p)) : Agree 2 f g := by
  unfold Agree at *
  rw [← sub_pow_char] at h
  by_cases hz : f-g = 0
  · rw [hz]; exact dvd_zero _
  have h₁ : 2*p ≤ ((f-g)^p).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff (pow_ne_zero _ hz)]; simpa using h
  rw [order_pow hz,Nat.mul_comm 2] at h₁
  suffices 2 ≤ (f-g).rootMultiplicity 0 by
    rw [le_rootMultiplicity_iff hz] at this; simpa using this
  exact Nat.le_of_mul_le_mul_left h₁ (Fact.out : p.Prime).pos

/-- At precision 2p, after cancelling common digits of the exponents,
the next digit still satisfies one exact first-moment equation. -/
theorem second_digit {p : ℕ} [CharP K p] [Fact p.Prime] {x : ι → K}
    (h : Agree (2*p) (factors s x m) (factors s x n))
    (hd : ∀ i ∈ s, low m p i = low n p i) :
    (∑ i ∈ s, ((digit m p i:K)-digit n p i)*x i) = 0 := by
  have he : factors s x (low m p) = factors s x (low n p) :=
    Finset.prod_congr rfl (fun i hi => by rw [hd i hi])
  rw [factors_split s x m p,factors_split s x n p,he,Agree,← mul_sub,
    xpow_cancel (by rw [factors_zero]; exact one_ne_zero)] at h
  have hv := (agree_frobenius (f := factors s x (digit m p))
    (g := factors s x (digit n p)) h).coeff (by decide : 1 < 2)
  simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
  rwa [factors_one,factors_one,neg_inj] at hv

end J2.Ninefold
