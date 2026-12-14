module

public import J2.GD.Positive.Power

/-! # Binary forms for a pair of marked points -/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open Polynomial

variable {K : Type*} [Field K] {P Q : Polynomial K} {m n : ℕ}

/-- The degree-n binary form of P evaluated on (a-bX,1-X). -/
def binary (a b : K) (n : ℕ) (P : Polynomial K) : Polynomial K :=
  P.sum fun i c => C c*(C a-C b*X)^i*(1-X)^(n-i)

namespace binary
variable (a b : K)

theorem add (n : ℕ) (P Q : Polynomial K) :
    binary a b n (P+Q) = binary a b n P+binary a b n Q :=
  sum_add_index _ _ _ (by simp) (by intros; simp only [map_add,add_mul])

@[simp] theorem zero (n : ℕ) : binary a b n 0 = 0 := by simp [binary]

theorem sub (n : ℕ) (P Q : Polynomial K) :
    binary a b n (P-Q) = binary a b n P-binary a b n Q := by
  rw [eq_sub_iff_add_eq,← add,sub_add_cancel]

theorem term (n i : ℕ) (r : K) : binary a b n (C r*X^i) =
    C r*(C a-C b*X)^i*(1-X)^(n-i) := by
  rw [C_mul_X_pow_eq_monomial]
  exact sum_monomial_index r _ (by simp)

theorem const (n : ℕ) (r : K) : binary a b n (C r) = C r*(1-X)^n := by
  simpa using term a b n 0 r

@[simp] theorem one (n : ℕ) : binary a b n 1 = (1-X)^n := by
  simpa using const a b n 1

theorem linear : binary a b 1 X = C a-C b*X := by
  simpa using term a b 1 1 1

theorem mul (hp : P.natDegree ≤ m) (hq : Q.natDegree ≤ n) :
    binary a b (m+n) (P*Q) = binary a b m P*binary a b n Q := by
  refine induction_with_natDegree_le (fun p => binary a b (m+n) (p*Q) =
    binary a b m p*binary a b n Q) m ?_ ?_ ?_ P hp
  · simp
  · intro i r _ hi
    refine induction_with_natDegree_le (fun q => binary a b (m+n) (C r*X^i*q) =
      binary a b m (C r*X^i)*binary a b n q) n ?_ ?_ ?_ Q hq
    · simp
    · intro j s _ hj
      rw [show C r*X^i*(C s*X^j) = C (r*s)*X^(i+j) by rw [map_mul,pow_add]; ring,
        term,term,term,map_mul,pow_add,show m+n-(i+j) = m-i+(n-j) by omega,pow_add]
      ring
    · intros
      rw [mul_add,add,add,mul_add]
      congr 1
  · intros
    rw [add_mul,add,add,add_mul]
    congr 1

theorem scale (hp : P.natDegree ≤ n) (d : K) :
    binary a b n (C d*P) = C d*binary a b n P := by
  simpa [const] using mul a b (show (C d).natDegree ≤ 0 by simp) hp

theorem degree (hp : P.natDegree ≤ n) : (binary a b n P).natDegree ≤ n := by
  refine induction_with_natDegree_le (fun p => (binary a b n p).natDegree ≤ n) n
    (by simp) ?_ ?_ P hp
  · intro i r _ hi
    rw [term]
    compute_degree
    all_goals omega
  · intro f g _ _ hf hg
    rw [add]
    exact natDegree_add_le_of_degree_le hf hg

theorem bottom (n : ℕ) (P : Polynomial K) :
    (binary a b n P).coeff 0 = P.eval a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add,coeff_add,eval_add,hp,hq]
  | monomial i r =>
    rw [← C_mul_X_pow_eq_monomial,term,coeff_zero_eq_eval_zero]
    simp

private theorem linear_power {T : Polynomial K} (ht : T.natDegree ≤ 1) (k : ℕ) :
    (T^k).coeff k = T.coeff 1^k := by
  simpa using (coeff_pow_of_natDegree_le (m := k) ht)

theorem top (hp : P.natDegree ≤ n) :
    (binary a b n P).coeff n = (-1)^n * P.eval b := by
  refine induction_with_natDegree_le (fun p => (binary a b n p).coeff n = (-1)^n*p.eval b)
    n (by simp) ?_ ?_ P hp
  · intro i r _ hi
    have h₁ : (C a-C b*X).natDegree ≤ 1 := by compute_degree
    have h₂ : (1-X : Polynomial K).natDegree ≤ 1 := by compute_degree
    have h₃ : ((C a-C b*X)^i).natDegree ≤ i := by rw [natDegree_pow]; simpa using Nat.mul_le_mul_left i h₁
    have h₄ : ((1-X : Polynomial K)^(n-i)).natDegree ≤ n-i := by
      rw [natDegree_pow]; simpa using Nat.mul_le_mul_left (n-i) h₂
    rw [term,mul_assoc,coeff_C_mul,← Nat.add_sub_of_le hi, Nat.add_sub_cancel_left,
      coeff_mul_add_eq_of_natDegree_le h₃ h₄,linear_power h₁,linear_power h₂,pow_add]
    simp only [coeff_sub,coeff_C_mul,coeff_C,coeff_one,coeff_X_one,one_ne_zero,↓reduceIte,
      zero_sub,mul_one,eval_mul,eval_C,eval_pow,eval_X]
    rw [neg_pow b]
    ring
  · intro f g _ _ hf hg
    rw [add,coeff_add,hf,hg,eval_add,mul_add]

/-- The chain rule, with no denominators or assumptions on the leading term. -/
theorem chain (hp : P.natDegree ≤ n) :
    (1-X)^2*derivative (binary a b n P)+(n:Polynomial K)*(1-X)*binary a b n P =
      (C a-C b)*binary a b n (derivative P) := by
  refine induction_with_natDegree_le (fun p =>
    (1-X)^2*derivative (binary a b n p)+(n:Polynomial K)*(1-X)*binary a b n p =
      (C a-C b)*binary a b n (derivative p)) n (by simp) ?_ ?_ P hp
  · intro i r _ hi
    have dh : derivative (C r*X^i) = C (r*i)*X^(i-1) := by
      rw [C_mul_X_pow_eq_monomial,derivative_monomial,C_mul_X_pow_eq_monomial]
    rw [term,dh,term]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    subst n
    rw [Nat.add_sub_cancel_left,derivative_mul,derivative_mul,derivative_C,zero_mul,zero_add,
      derivative_pow,derivative_sub,derivative_C,derivative_mul,derivative_C,derivative_X,
      derivative_pow,derivative_sub,derivative_one,derivative_X,map_mul]
    simp only [map_natCast]
    cases i
    · simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,pow_zero]
      cases k <;> simp only [Nat.succ_sub_one,Nat.cast_succ,
        Nat.cast_zero,pow_succ,pow_zero] <;> ring
    · rename_i i
      rw [Nat.succ_sub_one,show i.succ+k-i = k+1 by omega]
      cases k <;> simp only [Nat.succ_sub_one,
        Nat.add_zero,Nat.cast_zero,Nat.cast_add,Nat.cast_succ,pow_zero,pow_succ]
      all_goals ring
  · intro f g _ _ hf hg
    rw [add,map_add,map_add,add]
    linear_combination hf+hg

end binary

end J2.TwoRoots
