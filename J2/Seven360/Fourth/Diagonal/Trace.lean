module

public import J2.LogBlock.Window

/-! # Coefficient diagonals modulo a fixed power -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial
open scoped Classical

namespace Fourth
namespace Diagonal

open LogBlock

variable {K : Type*} [Field K] {P Q R H G A B D S L U V : K[X]} {m n i j d k : ℕ} {a b : K}


abbrev Tr (K : Type*) [Field K] (n : ℕ) := LogBlock.Cut (X : K[X]) n

abbrev drop (n : ℕ) : K[X] →+* Tr K n := proj X n

def series (n : ℕ) (f : ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range n, C (f i)*X^i

theorem series_at (f : ℕ → K) (hi : i < n) : (series n f).coeff i = f i := by
  simp [series,Finset.mem_range,hi]

theorem drop_coeff (h : ∀ i, i < n → P.coeff i = Q.coeff i) :
    drop n P = drop n Q := by
  rw [drop,same_cut]
  exact X_pow_dvd_iff.mpr fun i hi => by rw [coeff_sub,h i hi,sub_self]

theorem drop_exact (h : (drop n (X:K[X]))^i * drop n P = 0)
    (hi : P.natDegree+i < n) : P = 0 := by
  by_contra hn
  rw [← map_pow,← map_mul,drop,vanish] at h
  have hh := natDegree_le_of_dvd h (mul_ne_zero (pow_ne_zero i X_ne_zero) hn)
  rw [natDegree_mul (pow_ne_zero i X_ne_zero) hn,natDegree_X_pow,natDegree_X_pow] at hh
  omega

theorem drop_mul (h : ∀ k, k+i < n → P.coeff k = Q.coeff k) :
    (drop n (X:K[X]))^i * drop n P = (drop n X)^i * drop n Q := by
  rw [← map_pow,← map_mul,← map_mul]
  apply drop_coeff
  intro k hk
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rw [h _ (by omega)]
  rfl

def trace (d n : ℕ) (A B H : K[X]) : K[X] :=
  series n fun k => (H*B*A^k).coeff (d*k)

def diag (d n : ℕ) (A B H : K[X]) : Tr K n := drop n (trace d n A B H)

theorem trace_at (A B H : K[X]) (hi : i < n) :
    (trace d n A B H).coeff i = (H*B*A^i).coeff (d*i) := series_at _ hi

theorem diag_add (A B P Q : K[X]) :
    diag d n A B (P+Q) = diag d n A B P+diag d n A B Q := by
  rw [diag,diag,diag,← map_add]
  exact drop_coeff fun i hi => by rw [coeff_add,trace_at _ _ _ hi,trace_at _ _ _ hi,
    trace_at _ _ _ hi,add_mul,add_mul,coeff_add]

theorem diag_mul (A B P : K[X]) (a : K) :
    diag d n A B (C a*P) = drop n (C a)*diag d n A B P := by
  rw [diag,diag,← map_mul]
  exact drop_coeff fun i hi => by rw [coeff_C_mul,trace_at _ _ _ hi,trace_at _ _ _ hi,
    mul_assoc,mul_assoc,coeff_C_mul,mul_assoc]

theorem diag_step (A B P : K[X]) (hd : 0 < d) :
    diag d n A B (X^d*P) = drop n X*diag d n A B (A*P) := by
  rw [diag,diag,← map_mul]
  apply drop_coeff
  intro i hi
  rw [trace_at _ _ _ hi,mul_assoc,mul_assoc]
  cases i with
  | zero =>
    rw [Nat.mul_zero,coeff_X_pow_mul',ite_eq_right (not_le.mpr hd)]
    simp
  | succ i =>
    rw [Nat.mul_succ,coeff_X_pow_mul,coeff_X_mul,trace_at _ _ _ (by omega),pow_succ]
    ring_nf

end Diagonal

end Fourth

end J2.Seven360
