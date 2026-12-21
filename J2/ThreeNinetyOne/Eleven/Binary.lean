module

public import J2.ThreeNinetyOne.Eleven.Seventh
public import J2.Good.Family

/-! # Coefficients of a perturbed square of a linear form -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}

def quad (b p : K) := L b^2+C p*X^2

def binom (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => binom n i*(n-i)/(i+1)

theorem binom_eq (n i : ℕ) : binom n i = n.choose i := by
  induction i with
  | zero => simp [binom]
  | succ i ih => rw [binom,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def weight (n l i k : ℕ) := binom n k * binom (2*(n-k)+l) (i-2*k)

theorem quad_coeff (b p : K) (hn : i/2 ≤ n) (l : ℕ) :
    (L b^l*quad b p^n).coeff i =
      ∑ k ∈ Finset.range (i/2+1), (weight n l i k:K)*b^(i-2*k)*p^k := by
  rw [quad,add_comm (L b^2),add_pow,Finset.mul_sum,finsetSum_coeff]
  have ht (k : ℕ) :
      L b^l*((C p*X^2)^k*(L b^2)^(n-k)*(n.choose k:K[X])) =
      (C ((n.choose k:K)*p^k)*L b^(2*(n-k)+l))*X^(2*k) := by
    rw [map_mul,map_pow,map_natCast,pow_add,pow_mul,pow_mul,mul_pow]
    ring
  refine (Finset.sum_subset (s₁ := Finset.range (i/2+1))
    (Finset.range_mono (show i/2+1 ≤ n+1 from Nat.succ_le_succ hn)) (f := fun k =>
      (L b^l*((C p*X^2)^k*(L b^2)^(n-k)*(n.choose k:K[X]))).coeff i) (by
      intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [ht,coeff_mul_X_pow',ite_eq_right (by omega)])).symm.trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [ht,coeff_mul_X_pow',ite_eq_left (by omega),coeff_C_mul,lin_coeff,weight,
    binom_eq,binom_eq,Nat.cast_mul]
  ring

theorem red_line (hb : Red O b a) : RedPoly O (L b) (L a) :=
  (RedPoly.one O).add (hb.const.mul (.var _))

theorem red_quad (hb : Red O b a) (hp : Red O p 0) : RedPoly O (quad b p) (L a^2) := by
  have he := ((red_line hb).pow 2).add (hp.const.mul ((RedPoly.var O).pow 2))
  rw [map_zero,zero_mul,add_zero] at he
  exact he

theorem red_sum {ι : Type*} {s : Finset ι} {u : ι → K} {v : ι → ResidueField O}
    (h : ∀ k ∈ s, Red O (u k) (v k)) : Red O (∑ k ∈ s, u k) (∑ k ∈ s, v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Red.zero O
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

theorem red_sum_zero {ι : Type*} {s : Finset ι} {u : ι → K}
    (h : ∀ k ∈ s, Red O (u k) 0) : Red O (∑ k ∈ s, u k) 0 := by
  simpa only [Finset.sum_const_zero] using red_sum (v := fun _ => 0) h

theorem red_sum_single {ι : Type*} {s : Finset ι} {u : ι → K} {j : ι} (hj : j ∈ s)
    (h : ∀ k ∈ s, k ≠ j → Red O (u k) 0) (ht : Red O (u j) y) :
    Red O (∑ k ∈ s, u k) y := by
  classical
  rw [← Finset.add_sum_erase s u hj]
  have hz := red_sum_zero (s := s.erase j) (u := u) fun k hk =>
    h k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  simpa only [add_zero] using ht.add hz

theorem red_lower (hb : Red O b 1) (hp : Red O p 0)
    (h₇ : Red O (d*7) 0) (hk : 7 ∣ n) (l k : ℕ) :
    Red O (d*((n:K)*b^l*p^k)) 0 := by
  obtain ⟨r,rfl⟩ := hk
  rw [Nat.cast_mul,Nat.cast_ofNat,show d*(7*(r:K)*b^l*p^k) = d*7*r*b^l*p^k by ring]
  simpa only [zero_mul] using (((h₇.mul (.nat O r)).mul (hb.pow l)).mul (hp.pow k))

theorem red_upper (hb : Red O b 1) (hp : Red O p 0) (h₁₄ : Red O (d*p^14) y)
    (hk : 14 < k) (l n : ℕ) : Red O (d*((n:K)*b^l*p^k)) 0 := by
  rw [show d*((n:K)*b^l*p^k) = d*p^14*p^(k-14)*n*b^l by
    rw [mul_assoc d,← pow_add,Nat.add_sub_of_le hk.le]; ring]
  simpa only [zero_pow (by omega : k-14 ≠ 0),mul_zero,zero_mul] using
    (((h₁₄.mul (hp.pow (k-14))).mul (.nat O n)).mul (hb.pow l))

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
