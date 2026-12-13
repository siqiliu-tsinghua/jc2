module

public import J2.TwoTwenty.Verify.Arithmetic
public import J2.TwoTwenty.Frobenius

/-! # Computing individual coefficients of the two-factor families -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed Polynomial

def choose (n j : ℕ) :=
  if j ≤ n then n.factorial / (j.factorial*(n-j).factorial) else 0

def poly (f : ℕ → ℕ) : ℕ → Word
  | 0 => lit 0
  | i+1 => plus (poly f i) (prod (lit (f i%31)) (base^i,1))

def coeff (m n i : ℕ) : Expr :=
  scalar (poly (fun j => choose n j * choose m (i-j)) (i+1))

variable {E : Type*} [Field E] [CharP E 31] {σ : ℕ → E}

theorem choose_eq (n j : ℕ) : choose n j = n.choose j := by
  unfold choose
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

omit [CharP E 31] in
theorem monomial_word (t : E) (j : ℕ) : Encodes t (base^j,1) (t^j) :=
  ⟨X^j,by simp,by simp,by simp⟩

theorem poly_ok (t : E) (f : ℕ → ℕ) (i : ℕ) :
    Encodes t (poly f i) (∑ j ∈ Finset.range i, (f j:E)*t^j) := by
  induction i with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; exact word_zero t
  | succ i ih =>
    rw [Finset.sum_range_succ,poly]
    have hh : ((f i%31 : ℕ):E) = (f i:E) := by
      apply (CharP.natCast_eq_natCast E 31).mpr
      exact Nat.mod_mod ..
    have he := (constant t (f i%31)).mul (monomial_word t i)
    rw [hh] at he
    exact ih.add he

theorem coeff_ok (σ : ℕ → E) (m n i : ℕ) :
    Represents σ (coeff m n i) ((family m n (Check.value σ 2)).coeff i) := by
  have hh := Represents.constant (σ := σ)
    (poly_ok (Check.value σ 2) (fun j => choose n j * choose m (i-j)) (i+1))
  rw [coeff,family,mul_comm,mul_row]
  convert hh using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_linear,coeff_linear,one_pow,choose_eq,choose_eq,Nat.cast_mul]
  ring

end J2.TwoTwenty.Verify
