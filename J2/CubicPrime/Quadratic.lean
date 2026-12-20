module

public import J2.CubicPrime.Binary
public import J2.TwentyThree.Calculate

/-! # Eliminating the quadratic coefficient when the second linear factor is constant -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

open Check Fifteen37
local notation "L" => Good.linear

theorem quadratic (hH : H.coeff 0 = 1) (hd : H.natDegree ≤ 2) :
    H = 1+C (H.coeff 1)*X+C (H.coeff 2)*X^2 := by
  ext i
  by_cases hi : i ≤ 2
  · interval_cases i <;> simp [coeff_one,coeff_C_mul,coeff_X_pow,hH]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i)]
  simp [coeff_one,coeff_C_mul,coeff_X_pow,coeff_X,show i ≠ 0 by omega,
    show i ≠ 2 by omega,show 1 ≠ i by omega]

def alpha (i : ℕ) : ℕ := if i = 6 then 26 else 32
def beta (i : ℕ) : ℕ := if i = 6 then 10 else 27

theorem solve [CharP K 37] (ha : a ≠ 0) (hH : H.coeff 0 = 1) (hd : H.natDegree ≤ 2)
    (hi : i = 6 ∨ i = 7) (hz : (L a^28*H).coeff i = 0) :
    H.coeff 2 = alpha i*a^2+beta i*a*H.coeff 1 := by
  have hp : (37 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 37
  have hX (P : K[X]) : (P*X).coeff i = P.coeff (i-1) := by
    simpa using (coeff_mul_X_pow' P 1 i).trans (ite_eq_left (by omega : 1 ≤ i))
  rw [quadratic hH hd,mul_add,mul_add,mul_one,coeff_add,coeff_add,
    ← mul_assoc,hX,coeff_mul_C,← mul_assoc,coeff_mul_X_pow',ite_eq_left
      (by omega : 2 ≤ i),coeff_mul_C,ElevenFive.coeff_linear,ElevenFive.coeff_linear,
    ElevenFive.coeff_linear] at hz
  rcases hi with rfl|rfl
  · norm_num [alpha,beta]
    apply mul_left_cancel₀ (pow_ne_zero 4 ha)
    norm_num [← fast_eq,fast,Nat.factorial] at hz
    linear_combination 8*hz -
      (81458*a^6+21250*a^5*H.coeff 1+4427*a^4*H.coeff 2)*hp
  norm_num [alpha,beta]
  apply mul_left_cancel₀ (pow_ne_zero 5 ha)
  norm_num [← fast_eq,fast,Nat.factorial] at hz
  linear_combination 14*hz -
    (448016*a^7+142551*a^6*H.coeff 1+37187*a^5*H.coeff 2)*hp

def slot (i : ℕ) : Check.Sum := [(4,alpha i),(6,beta i)]
def quad (i : ℕ) := TwentyThree.quad [(3,1)] (slot i)

/-- The same binomial expansion as in the degree nineteen calculation, with
the factorial formula for the two binomial coefficients. -/
def fastPower (s : Series) (n : ℕ) : Series := fun i =>
  foldSums ((List.range (n+1)).map fun j =>
    if j ≤ i ∧ i ≤ 2*j then
      scaleSum ((fast n j:ℤ)*(fast j (i-j):ℤ))
        (mul (TwentyThree.scalarPow (s 1) (j-(i-j))) (TwentyThree.scalarPow (s 2) (i-j)))
    else [])

theorem read_power {σ : ℕ → K} {s : Series} (h : TwentyThree.Normal σ s H) (n : ℕ) :
    ModelsCoeffs σ (fastPower s n) (H^n) := by
  have he : fastPower s n = TwentyThree.power s n := by
    funext i
    simp only [fastPower,TwentyThree.power,fast_eq]
  rw [he]
  exact TwentyThree.model_power h n

def spectrum (i : ℕ) := (bin 2 26).prod (fastPower (quad i) 30)

theorem read_slot (a b : K) (i : ℕ) : Check.eval (test a b) (slot i) =
    alpha i*a^2+beta i*a*b := by
  rw [slot,Check.eval,Check.eval,show 4 = (2:ℕ)^2 by decide,show 6 = (2:ℕ)*3 by decide,
    value_pow,value_mul,value_prime _ (by decide : Nat.Prime 2),
    value_prime _ (by decide : Nat.Prime 3)]
  simp [test,Check.eval,mul_assoc]

theorem read_spectrum (hH : H.coeff 0 = 1) (hd : H.natDegree ≤ 2)
    (hz : H.coeff 2 = alpha i*a^2+beta i*a*H.coeff 1) :
    ModelsCoeffs (test a (H.coeff 1)) (spectrum i) (L a^26*H^30) := by
  have ht : TwentyThree.Normal (test a (H.coeff 1)) (quad i) H := by
    change H = 1+C (Check.eval (test a (H.coeff 1)) [(3,1)])*X+
      C (Check.eval (test a (H.coeff 1)) (slot i))*X^2
    rw [read_slot,← hz,Check.eval,value_prime _ (by decide : Nat.Prime 3)]
    simpa [Check.eval,test] using quadratic hH hd
  exact (bin_read _ _ (by decide : Nat.Prime 2)).prod (read_power ht 30)

def pair37 (i : ℕ) : List Check.Sum :=
  [minus (spectrum i 37) [(3^37,1)], minus (spectrum i 74) [(4^37,alpha i),(6^37,beta i)]]

theorem pair37_rows [CharP K 37] (ha : a ≠ 0) (hH : H.coeff 0 = 1) (hd : H.natDegree ≤ 2)
    (hi : i = 6 ∨ i = 7) (hz : (L a^28*H).coeff i = 0)
    (hc : contract 37 (L a^26*H^30) = H.map (frobenius K 37)) :
    Zeroes (test a (H.coeff 1)) (pair37 i) := by
  have he := solve ha hH hd hi hz
  have ha' := read_spectrum hH hd he
  intro q hq
  simp only [pair37,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · rw [eval_minus,ha',contract_one hc,Check.eval,value_pow,value_prime _ (by decide : Nat.Prime 3)]
    simp [test,Check.eval]
  have h₂ := congrArg (fun f : K[X] => f.coeff 2) hc
  rw [coeff_contract (by decide),coeff_map,frobenius_def] at h₂
  rw [eval_minus,ha',h₂,Check.eval,Check.eval,value_pow,value_pow,
    show (4:ℕ) = 2^2 by decide,show (6:ℕ) = 2*3 by decide,value_mul,value_pow,
    value_prime _ (by decide : Nat.Prime 2),value_prime _ (by decide : Nat.Prime 3)]
  rw [he,add_pow_char,mul_pow,mul_pow,mul_pow]
  have hn (j : ℕ) : (j:K)^37 = j := by rw [← frobenius_def,map_natCast]
  simp [test,Check.eval,hn,mul_assoc,mul_pow]

end J2.CubicPrime
