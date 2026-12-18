module

public import J2.Seven360.Fourth.Diagonal.Divisor

/-! # Expansion at infinity and removal of an initial zero segment -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


theorem low_rem (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X]) :
    (P %ₘ D).natDegree ≤ n := by
  have := mod_degree hd (by omega) P
  omega

theorem reflect_step (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X]) :
    reflect n (P %ₘ D) = C (read D P)*reflect (n+1) D+
      X*reflect n ((X*P) %ₘ D) := by
  have h := congrArg (reflect (n+1)) (read_step hd hm P)
  rw [reflect_add,reflect_C_mul,extend (low_rem hd hm _),mul_comm X,
    reflect_mul _ _ (low_rem hd hm _) natDegree_X.le,
    ← pow_one (X:K[X]),reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,mul_one] at h
  rw [pow_one] at h
  exact h.trans (add_comm ..)

theorem tail_sum (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X]) (k : ℕ) :
    reflect n (P %ₘ D) =
      reflect (n+1) D*series k (fun j => read D (X^j*P))+
        X^k*reflect n ((X^k*P) %ₘ D) := by
  induction k with
  | zero => simp [series]
  | succ k ih =>
    rw [ih,reflect_step hd hm (X^k*P)]
    simp only [series,Finset.sum_range_succ,pow_succ]
    ring_nf

theorem early_zero (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X])
    (hh : ∀ j, j < k → read D (X^j*P) = 0) :
    X^k*(P %ₘ D) = (X^k*P) %ₘ D := by
  induction k with
  | zero => simp
  | succ k ih =>
    specialize ih fun j hj => hh _ (by omega)
    rw [pow_succ',mul_assoc,ih,read_step hd hm,hh _ (by omega),map_zero,zero_mul,
      add_zero,mul_assoc]

theorem tail_entry (hd : D.Monic) (hm : D.natDegree = n+1) (P : K[X])
    (hk : k ≤ n) (hh : ∀ j, j < k → read D (X^j*P) = 0) (m : ℕ) :
    (P %ₘ D).natDegree ≤ n-k ∧
    drop m (reflect (n-k) (P %ₘ D)) =
      drop m (reflect (n+1) D)*drop m (series m (fun j => read D (X^(j+k)*P))) := by
  have he := early_zero hd hm P hh
  have hl := low_rem hd hm (X^k*P)
  rw [← he] at hl
  have hi : (P %ₘ D).natDegree ≤ n-k := by
    by_cases hs : P %ₘ D = 0
    · simp [hs]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hs,natDegree_X_pow] at hl
    omega
  refine ⟨hi,?_⟩
  have hs : reflect n ((X^k*P) %ₘ D) = reflect (n-k) (P %ₘ D) := by
    have ht := reflect_mul ((X:K[X])^k) _ ((natDegree_X_pow (R := K) k).le) hi
    rw [Nat.add_sub_of_le hk,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,one_mul,
      he] at ht
    exact ht
  rw [← hs,tail_sum hd hm _ m,map_add,map_mul,map_mul,map_pow,
    show (drop m (X:K[X]))^m = 0 from nil X m,zero_mul,add_zero]
  simp only [pow_add,mul_assoc]

end Diagonal

end Fourth

end J2.Seven360
