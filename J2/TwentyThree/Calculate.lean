module

public import J2.TwentyThree.Rows
public import J2.Check.Series
public import J2.Check.Modular

/-! # Reading the order nineteen relation and the two square root tests -/

@[expose] public section
noncomputable section
namespace J2.TwentyThree
open Polynomial GD Check

variable {K : Type*} [Field K] {σ : ℕ → K} {f g l A B T S : K[X]}

def quad (a b : Check.Sum) : Series
  | 0 => [(1,1)]
  | 1 => a
  | 2 => b
  | _ => []

def scalarPow (s : Check.Sum) : ℕ → Check.Sum
  | 0 => [(1,1)]
  | n+1 => mul s (scalarPow s n)

theorem scalarPow_eval (s : Check.Sum) (n : ℕ) :
    Check.eval σ (scalarPow s n) = (Check.eval σ s)^n := by
  induction n with
  | zero => simp [scalarPow,Check.eval,value_one]
  | succ n ih => rw [scalarPow,Check.eval_mul,ih,pow_succ']

/-- Expand (1 + X(a + bX))^n by the two binomial coefficients. -/
def power (s : Series) (n : ℕ) : Series := fun i =>
  foldSums ((List.range (n+1)).map fun j =>
    if j ≤ i ∧ i ≤ 2*j then
      scaleSum ((n.choose j:ℤ)*(j.choose (i-j):ℤ))
        (mul (scalarPow (s 1) (j-(i-j))) (scalarPow (s 2) (i-j)))
    else [])

def Normal (σ : ℕ → K) (s : Series) (A : K[X]) : Prop :=
  A = 1+C (Check.eval σ (s 1))*X+C (Check.eval σ (s 2))*X^2

theorem model_power {s : Series} (h : Normal σ s A) (n : ℕ) :
    ModelsCoeffs σ (power s n) (A^n) := by
  let a := Check.eval σ (s 1)
  let b := Check.eval σ (s 2)
  have he : A = X * Good.dilate b (X+C a) + 1 := by
    rw [h, map_add,Good.dilate_C,Good.dilate_X]
    unfold a b
    ring
  intro i
  rw [he,add_pow,← lcoeff_apply,map_sum,power,eval_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [lcoeff_apply,one_pow,mul_one,← C_eq_natCast,coeff_mul_C,mul_pow,← map_pow]
  by_cases hj : j ≤ i
  · rw [coeff_X_pow_mul',ite_eq_left hj,Good.coeff_dilate,coeff_X_add_C_pow]
    by_cases hi : i ≤ 2*j
    · rw [ite_eq_left ⟨hj,hi⟩,eval_scaleSum,Check.eval_mul,scalarPow_eval,scalarPow_eval]
      push_cast
      unfold a b
      ring
    rw [ite_eq_right (by omega),Nat.choose_eq_zero_of_lt (by omega : j < i-j)]
    simp [Check.eval]
  rw [ite_eq_right (by omega : ¬ (j ≤ i ∧ i ≤ 2*j)),coeff_X_pow_mul',ite_eq_right hj,zero_mul]
  rfl

def constraint (s t : Series) : Check.Sum :=
  minus (scaleSum 2 ((power s 11).prod (power t 7) 19)) (scalarPow (t 1) 19)

def small (s t : Series) : Series := (power s 13).prod (power t 10)

def determinant (u : Series) : Check.Sum :=
  minus (scaleSum 5 (mul (u 8) (u 10))) (scaleSum 6 (mul (u 9) (u 9)))

def inputs (s t : Series) (b : Bool) : List Check.Sum :=
  [constraint s t, if b then small s t 8 else determinant (small s t)]

def Both (S : K[X]) : Prop :=
  S.coeff 8 ≠ 0 ∧ 5*S.coeff 8*S.coeff 10 ≠ 6*S.coeff 9^2

theorem read [CharP K 19] {s t : Series} (q : Quadratics f g l A B)
    (ht : T.coeff 0 = 1) (he : f = A^7*T) (hs : S.coeff 0 = 1)
    (hr : Agree 11 (S^2) f)
    (ha : Normal σ s A) (hb : Normal σ t T) (hn : ¬Both S) :
    ∃ b, Zeroes σ (inputs s t b) := by
  have h₀ : Check.eval σ (t 1) = T.coeff 1 := by
    rw [hb]; simp [coeff_one,coeff_X_pow]
  have h₁ : Check.eval σ (constraint s t) = 0 := by
    rw [constraint,eval_minus,eval_scaleSum,(model_power ha _).prod (model_power hb _),
      scalarPow_eval,h₀]
    push_cast
    exact sub_eq_zero.mpr (q.relation ht he)
  have h₂ (i : ℕ) (hi : i < 11) : Check.eval σ (small s t i) = S.coeff i :=
    ((model_power ha 13).prod (model_power hb 10) i).trans ((q.root he hs hr).coeff hi).symm
  by_cases hh : S.coeff 8 = 0
  · exact ⟨true,((Check.empty _).cons ((h₂ 8 (by decide)).trans hh)).cons h₁⟩
  have h : 5*S.coeff 8*S.coeff 10 = 6*S.coeff 9^2 := Classical.byContradiction fun hc => hn ⟨hh,hc⟩
  refine ⟨false,((Check.empty _).cons (show Check.eval σ (determinant (small s t)) = 0 from ?_)).cons h₁⟩
  rw [determinant,eval_minus,eval_scaleSum,eval_scaleSum,Check.eval_mul,Check.eval_mul,h₂ 8 (by decide),
    h₂ 9 (by decide),h₂ 10 (by decide)]
  push_cast
  linear_combination h

end J2.TwentyThree
