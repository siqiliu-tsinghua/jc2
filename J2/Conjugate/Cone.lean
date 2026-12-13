module

public import J2.Eleven.Obstruction

/-! # The extra second-order term for a conjugate pair

Writing D = Y² - c X, the change to D/Y and X/D² contributes
c(2 A' - 3 A/Z) in the second row. We clear Z before reduction.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Conjugate

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K} {B N p q S T : Polynomial K} {κ k c : K} {m : ℕ}
open Eleven Good

def cone {R : Type*} [CommRing R] (A U : Polynomial R) (r c : R) :=
  X*constraint A U r 0 0 0+30*C c*A*(2*X*derivative A-3*A)

def reduced (d : K) (U : Polynomial K) (r c : K) :=
  X*quotient d U r 0 0 0 + 30*C c*(X*(X+1))*(2*X*(9*X+C d)-3*(X*(X+1)))

theorem factor_cone (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (he : i+j = 9)
    (U : Polynomial K) (r c : K) :
    cone (base i j) U r c = base (i-1) (j-1)^2 * reduced (i:K) U r c := by
  obtain ⟨ha,hd,_⟩ := base_diff (K := K) i j hi hj he
  rw [cone,factor i j hi hj he,hd,ha,reduced,map_natCast]
  ring

theorem reduced_endpoints {d : K} (h : reduced d U r c = 0) :
    5*r*(9-d)*(6-d) = 0 ∧ (r = 0 → 30*c*(2*d-3) = 0) := by
  constructor
  · have he := congrArg (eval (-1)) h
    simp only [reduced,quotient,eval_add,eval_mul,eval_sub,eval_pow,eval_ofNat,eval_zero,
      eval_one,eval_X,eval_C] at he
    linear_combination -he
  rintro rfl
  have he : 6*X*(X+1)*((5*(9*X+C d)-6*(X+1))*U-3*X*(X+1)*derivative U) +
      30*C c*(X+1)*(2*(9*X+C d)-3*(X+1)) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero)
    simp only [reduced,quotient,map_zero] at h
    linear_combination h
  have hh := congrArg (eval 0) he
  simp only [eval_add,eval_mul,eval_sub,eval_ofNat,eval_zero,eval_one,eval_X,eval_C] at hh
  linear_combination hh

variable [CharP K 19]

theorem reduced_zero {j : ℕ} (hj : j = 2 ∨ j = 7) (h : reduced (j:K) U r c = 0)
    (hl : U.natDegree ≤ 13) : r = 0 ∧ c = 0 ∧ U = 0 := by
  have h₅ : (5:K) ≠ 0 := by simpa using small_cast (K := K) 5 (by decide) (by decide)
  have h₆ : (6:K) ≠ 0 := by simpa using small_cast (K := K) 6 (by decide) (by decide)
  have h₃₀ : (30:K) ≠ 0 := by convert mul_ne_zero h₅ h₆ using 1; norm_num
  have h₉ : (9:K)-j ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 9),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  have hh : (6:K)-j ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 6),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  have hk : 2*(j:K)-3 ≠ 0 := by
    rw [sub_ne_zero,← Nat.cast_ofNat (R := K) (n := 2),← Nat.cast_mul,
      ← Nat.cast_ofNat (R := K) (n := 3),Ne,CharP.natCast_eq_natCast _ 19]
    rcases hj with rfl|rfl <;> decide
  obtain ⟨hr,hc⟩ := reduced_endpoints h
  simp only [mul_eq_zero,h₅,h₉,hh,false_or,or_false] at hr
  specialize hc hr
  simp only [mul_eq_zero,h₃₀,hk,false_or,or_false] at hc
  subst r c
  rw [reduced,map_zero,mul_zero,zero_mul,zero_mul,add_zero] at h
  have hq := (mul_eq_zero.mp h).resolve_left X_ne_zero
  exact ⟨rfl,rfl,(quotient_zero hj hq (by simp) hl).2.2.2.2⟩

theorem cone_zero {i j : ℕ} (hi : i = 2 ∨ i = 7) (he : i+j = 9)
    (h : (cone (base i j) U r c).natDegree ≤ 13)
    (hl : U.natDegree ≤ 13) : r = 0 ∧ c = 0 ∧ U = 0 := by
  apply reduced_zero hi _ hl
  rw [factor_cone i j (by omega) (by omega) he,base] at h
  have hn : (X+1:Polynomial K) ≠ 0 := by simpa using (X_add_C_ne_zero (1:K))
  have hu := pow_ne_zero 2 (mul_ne_zero (pow_ne_zero (i-1) (X_ne_zero (R := K)))
    (pow_ne_zero (j-1) hn))
  by_contra hq
  rw [natDegree_mul hu hq,natDegree_pow,natDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hn),natDegree_X_pow,natDegree_pow,show (X+1:Polynomial K).natDegree = 1
        by simp] at h
  omega

end J2.Conjugate
