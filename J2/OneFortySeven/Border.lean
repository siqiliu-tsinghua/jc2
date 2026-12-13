module

public import J2.OneFortySeven.Rows

/-! # Reading off the exact powers on the vertical boundary -/

@[expose] public section
namespace J2.OneFortySeven
open Check Polynomial

def borderRow (r e n : ℕ) : Row :=
  pairRow (grid r e 0 (n+(r+2)*e)) (1,1) (-1) ++
  (List.range (n+1)).flatMap fun i =>
    pairRow (label 1 ^ i,1) (1,1) (↑(e.choose i * e.choose (n-i):ℕ))

def shapeRow (r : ℕ) : Row :=
  if r = 2 then [(label 1,label 1,2),(label 1,1,1),(1,1,2)] else [(label 1,1,1)]

def trimRow (r j : ℕ) : Row :=
  if 0 < j ∧ j*(r*3) < 21 then
    pairRow (grid r 7 (21-j*(r*3)) (j*(r*(r+2)))) (1,1) 1
  else []

def initialRow (r : ℕ) (v : ℤ) : Row :=
  pairRow (grid r r (7-r) (r*(r+2)-7)) (1,1) 1 ++ [(1,1,-v)]

variable {K : Type*} [Field K] {r e : ℕ} {σ : ℕ → K}
  {T : Plane K} {g : K}

theorem linear_pow (g : K) (e n : ℕ) :
    ((1+C g*X)^e).coeff n = g^n * (e.choose n:K) := by
  induction e generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp [coeff_one]
  | succ e ih =>
    rw [pow_succ,mul_add,mul_one,← mul_assoc,coeff_add]
    cases n with
    | zero => simp [ih]
    | succ n =>
      rw [coeff_mul_X,coeff_mul_C,ih,ih,Nat.choose,Nat.cast_add,pow_succ]
      ring

theorem border_sum (r e : ℕ) (g : K) (n : ℕ) :
    (mother r g ^ e).coeff (n+(r+2)*e) =
      ∑ i ∈ Finset.range (n+1), g^i * (e.choose i:K) * (e.choose (n-i):K) := by
  rw [mother,mul_pow,mul_pow,← pow_mul,mul_assoc,coeff_X_pow_mul,
    mul_comm,add_comm (1:Polynomial K) X,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun (j k : ℕ) =>
      (((1+C g*X : Polynomial K)^e).coeff j)*(((X:Polynomial K)+1)^e).coeff k)]
  simp only [linear_pow,coeff_X_add_one_pow]

theorem border_row (hp : Represents σ (grid r e) T) (hb : border T = mother r g ^ e)
    (hg : value σ (label 1) = g) (n : ℕ) : rowValue σ (borderRow r e n) = 0 := by
  rw [borderRow,row_append,row_pair,hp,entry,← border_coeff,hb,border_sum,row_range]
  simp only [Int.cast_neg,Int.cast_one,value_one,one_mul,mul_one,neg_mul,
    neg_add_eq_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [row_pair]
  simp only [Int.cast_natCast,Int.cast_one,value_pow,hg,value_one]
  push_cast
  ring

theorem shape_row (h : Shape r g) (hg : value σ (label 1) = g) :
    rowValue σ (shapeRow r) = 0 := by
  rcases h with ⟨rfl,hg'⟩|⟨rfl,rfl⟩
  · norm_num [shapeRow,rowValue,value_one,hg]
    linear_combination hg'
  · norm_num [shapeRow,rowValue,value_one,hg]

noncomputable def initial (r : ℕ) (P : Plane K) := entry P (7-r) (r*(r+2)-7)

theorem initial_row {v : ℤ} (hp : Represents σ (grid r r) T) (hv : initial r T = v) :
    rowValue σ (initialRow r v) = 0 := by
  rw [initialRow,row_append,row_pair,hp]
  simp [initial] at hv
  simp [rowValue,value_one,hv]

def Cleared (r : ℕ) (Q : Plane K) : Prop :=
  ∀ n j : ℕ, 0 < n → n < 21 → n+j*(r*3) = 21 → entry Q n (j*(r*(r+2))) = 0

theorem cleared_row (hr : 0 < r) (hq : Represents σ (grid r 7) T) (hc : Cleared r T)
    (j : ℕ) : rowValue σ (trimRow r j) = 0 := by
  rw [trimRow]
  split
  · rename_i hj
    have hl := Nat.mul_pos hj.1 (by omega : 0 < r*3)
    rw [row_pair,hq,hc _ _ (by omega) (by omega) (by omega),mul_zero,zero_mul]
  · rfl

end J2.OneFortySeven
