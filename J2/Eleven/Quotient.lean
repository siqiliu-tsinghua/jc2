module

public import J2.Eleven.Constraint

/-! # Vanishing of every projective coordinate after reduction -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {d : K}

theorem endpoints (h : quotient d U r s t b = 0) :
    5*t*d*(d-3) = 0 ∧ 5*(r-2*s+t)*(9-d)*(6-d) = 0 := by
  have h₁ := congrArg (eval 0) h
  have h₂ := congrArg (eval (-1)) h
  simp only [quotient,eval_add,eval_mul,eval_sub,eval_pow,eval_ofNat,eval_zero,eval_one,eval_X,
    eval_C] at h₁ h₂
  constructor
  · linear_combination h₁
  · linear_combination h₂

theorem last_order (h : quotient d U 0 0 0 b = 0)
    (hd : d ≠ 0) (h₅ : (5:K) ≠ 0) (h₆ : (6:K) ≠ 0) :
    b = 0 ∧ (U ≠ 0 → 5*d = 6+3*(U.rootMultiplicity 0:K)) := by
  have he : 5*C b*(9*X+C d) +
      X*((5*(9*X+C d)-6*(X+1))*U-3*(X+1)*(X*derivative U)) = 0 := by
    have h6 : (6:Polynomial K) ≠ 0 := by simpa only [map_ofNat] using C_ne_zero.mpr h₆
    have hplus : (X+1:Polynomial K) ≠ 0 := by simpa using (X_add_C_ne_zero (1:K))
    apply mul_left_cancel₀ (mul_ne_zero h6 (mul_ne_zero X_ne_zero hplus))
    simp only [quotient,map_zero] at h
    linear_combination h
  have h₀ := congrArg (eval 0) he
  simp only [eval_add,eval_mul,eval_ofNat,eval_zero,eval_X,eval_C,mul_zero,zero_mul,zero_add,
    add_zero] at h₀
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right hd)).resolve_left h₅
  refine ⟨hb,fun hu => ?_⟩
  rw [hb,map_zero,mul_zero,zero_mul,zero_add] at he
  replace he := (mul_eq_zero.mp he).resolve_left X_ne_zero
  obtain ⟨V,hV,hv⟩ := order_factor hu 0
  have ht := at_order_derivative hV
  rw [map_zero,sub_zero] at hV ht
  have hw : (5*(9*X+C d)-6*(X+1))*V -
      3*(X+1)*((U.rootMultiplicity 0:Polynomial K)*V+X*derivative V) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero (U.rootMultiplicity 0) X_ne_zero)
    rw [ht] at he
    conv at he => lhs; lhs; rhs; rw [hV]
    linear_combination he
  have hp := congrArg (eval 0) hw
  simp only [eval_sub,eval_add,eval_mul,eval_ofNat,eval_X,eval_C,eval_natCast,eval_one,eval_zero]
    at hp
  apply mul_right_cancel₀ hv
  linear_combination hp

variable [CharP K 19]

theorem small_cast (n : ℕ) (hn : 0 < n) (hu : n < 19) : (n:K) ≠ 0 := by
  rw [← Nat.cast_zero (R := K),Ne,CharP.natCast_eq_natCast _ 19]
  change ¬ n%19 = 0%19
  omega

theorem quotient_zero {j : ℕ} (hj : j = 2 ∨ j = 7)
    (h : quotient (j:K) U r s t b = 0) (hs : r*t = s^2) (hl : U.natDegree ≤ 13) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ b = 0 ∧ U = 0 := by
  have h₅ : (5:K) ≠ 0 := by simpa using small_cast (K := K) 5 (by decide) (by decide)
  have h₆ : (6:K) ≠ 0 := by simpa using small_cast (K := K) 6 (by decide) (by decide)
  have hd := small_cast (K := K) j (by omega) (by omega)
  have h₃ : (j:K)-3 ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 3),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  have h₉ : (9:K)-j ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 9),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  have hh : (6:K)-j ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 6),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  obtain ⟨ht,hr⟩ := endpoints h
  simp only [mul_eq_zero,hd,h₃,h₅,h₉,hh,false_or,or_false] at ht hr
  subst t
  rw [mul_zero,eq_comm,sq_eq_zero_iff] at hs
  subst s
  rw [mul_zero,sub_zero,add_zero] at hr
  subst r
  obtain ⟨hb,hv⟩ := last_order h hd h₅ h₆
  refine ⟨rfl,rfl,rfl,hb,?_⟩
  by_contra hu
  let i := U.rootMultiplicity 0
  have hi : i ≤ 13 := (order_le_degree _ _).trans hl
  have ht : ((5*j:ℕ):K) = ((6+3*i:ℕ):K) := by push_cast; exact hv hu
  rw [CharP.natCast_eq_natCast] at ht
  change (5*j)%19 = (6+3*i)%19 at ht
  omega

theorem base_zero {i j : ℕ} (hi : i = 2 ∨ i = 7) (hj : i+j = 9)
    (h : (constraint (base i j) U r s t b).natDegree ≤ 12) (hs : r*t = s^2)
    (hl : U.natDegree ≤ 13) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ b = 0 ∧ U = 0 := by
  apply quotient_zero hi _ hs hl
  rw [factor i j (by omega) (by omega) hj] at h
  have hn : (X+1:Polynomial K) ≠ 0 := by simpa using (X_add_C_ne_zero (1:K))
  have hu := pow_ne_zero 2 (mul_ne_zero (pow_ne_zero (i-1) (X_ne_zero (R := K)))
    (pow_ne_zero (j-1) hn))
  by_contra hq
  rw [base,natDegree_mul hu hq,natDegree_pow,natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hn),natDegree_X_pow,natDegree_pow,show (X+1:Polynomial K).natDegree = 1
        by simp] at h
  omega

end J2.Eleven
