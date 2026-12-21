module

public import J2.Pair400.Secant
public import J2.TwoTwenty.Verify.Coordinates

/-! # 归一化一阶差的递推与最高三项检验 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open Check.Packed TwoTwenty.Verify

def step (j : ℕ) := [5,9,19,27,11,8,15,21,20][j]?.getD (0:ℕ)

def change (k : K[X]) (u : K) : ℕ → K
  | 0 => 0
  | i+1 => step i*(k.coeff i+u*change k u i)

def tailTerm (m n r s : ℕ) (t u : K) (i : ℕ) :=
  ∑ j ∈ Finset.range (i+1), (family r s t).coeff j*change (family m n t) u (i-j)

def TailTest (m n r s N : ℕ) (t u : K) :=
  ∀ i, N < i → i < 10 → tailTerm m n r s t u i = 0

def diffExpr (m n : ℕ) : ℕ → Expr
  | 0 => []
  | i+1 => mul (scalar (lit (step i)))
      (merge (Verify.coeff m n i) (mul (variableAt 3) (diffExpr m n i)))

def tailExpr (m n r s i : ℕ) :=
  accumulate (fun j => mul (Verify.coeff r s j) (diffExpr m n (i-j))) (i+1)

def polyExpr (v : List ℕ) :=
  scalar (poly (fun j => v[j]?.getD 0) v.length)

def atParam (v : List ℕ) (t : K) :=
  ∑ i ∈ Finset.range v.length, (v[i]?.getD 0:K)*t^i

def checks (m n r s N : ℕ) (v : List ℕ) :=
  ((List.range 10).filter (N < ·)).map (tailExpr m n r s) ++ [polyExpr v]

def checkTail (m n r s N : ℕ) (v : List ℕ) (cert : Multipliers) :=
  force (checks m n r s N v) (scalar (lit 1)) cert

def lab (t u : K) : ℕ → K := fun i => if i = 2 then t else u

variable [CharP K 31]

theorem step_identity (i : ℕ) (hi : i < 9) :
    (1-5*((i:K)+1))*step i = (i:K)-20 := by
  have hp : (31:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 31
  interval_cases i <;> simp only [step,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.getD_some] <;> push_cast
  · ring
  · linear_combination (-2)*hp
  · linear_combination (-8)*hp
  · linear_combination (-16)*hp
  · linear_combination (-8)*hp
  · linear_combination (-7)*hp
  · linear_combination (-16)*hp
  · linear_combination (-26)*hp
  · linear_combination (-28)*hp

theorem coeff_rep (t u : K) (m n i : ℕ) :
    Represents (lab t u) (Verify.coeff m n i) ((family m n t).coeff i) := by
  have hw := coeff_ok (lab t u) m n i
  rwa [Check.value_prime _ (by decide : Nat.Prime 2)] at hw

theorem diff_rep (t u : K) (m n i : ℕ) :
    Represents (lab t u) (diffExpr m n i) (change (family m n t) u i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (Represents.constant (Check.Packed.constant _ (step i))).times
      ((coeff_rep t u m n i).add ((prime _ (by decide : Nat.Prime 3)).times ih))

theorem tail_rep (t u : K) (m n r s i : ℕ) :
    Represents (lab t u) (tailExpr m n r s i) (tailTerm m n r s t u i) :=
  Represents.sum fun j _ => (coeff_rep t u r s j).times (diff_rep t u m n (i-j))

theorem param_rep (t u : K) (v : List ℕ) :
    Represents (lab t u) (polyExpr v) (atParam v t) := by
  have hw := Represents.constant (σ := lab t u)
    (poly_ok (Check.value (lab t u) 2) (fun j => v[j]?.getD 0) v.length)
  rwa [Check.value_prime _ (by decide : Nat.Prime 2)] at hw

theorem TailTest.impossible {v : List ℕ} {cert : Multipliers}
    (h : TailTest m n r s N t u) (ht : atParam v t = 0)
    (hc : checkTail m n r s N v cert = true) : False := by
  have hs : Relations (lab t u) 2 (checks m n r s N v) := by
    intro z hz
    rw [checks,List.mem_append,List.mem_singleton] at hz
    rcases hz with hz|rfl
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      simp only [List.mem_filter,List.mem_range,decide_eq_true_eq] at hi
      have hh := tail_rep t u m n r s i
      rw [h i hi.2 hi.1] at hh
      exact hh
    have hh := param_rep t u v
    rwa [ht] at hh
  exact one_ne_zero (force_zero hs (Represents.constant (word_one _)) hc)

def polyTen : List ℕ := [0,7,28,1,23,16,12,1]
def polyTwo : List ℕ := [17,27,16,30,10,14,9,1]
def polyMixed : List ℕ := [2,21,30,10]
def polyJoint : List ℕ := [30,1]
def polySingle : List ℕ := [0,1]

end J2.Pair400
