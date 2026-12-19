module

public import J2.ThreeEightyFour.TripleBinary

/-! # Dual certificates on fourteen coefficients -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial

variable {K : Type*} [Field K]
    {P Q : K[X]} {l : ℕ → K}

/-- A linear functional on the first fourteen Taylor coefficients. -/
def pairing (l : ℕ → K) (P : K[X]) := ∑ i ∈ Finset.range 14, l i*P.coeff i

theorem pairing_add : pairing l (P+Q) = pairing l P+pairing l Q := by
  simp [pairing,mul_add,Finset.sum_add_distrib]

theorem pairing_sub : pairing l (P-Q) = pairing l P-pairing l Q := by
  simp [pairing,mul_sub,Finset.sum_sub_distrib]

theorem pairing_scale (a : K) : pairing l (C a*P) = a*pairing l P := by
  unfold pairing
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul];ring

theorem pairing_term (a : K) (i : ℕ) :
    pairing l (C a*X^i) = if i < 14 then l i*a else 0 := by
  simp [pairing,mul_ite]

theorem pairing_sum (s : Finset ℕ) (p : ℕ → K[X]) :
    pairing l (∑ i ∈ s, p i) = ∑ i ∈ s, pairing l (p i) := by
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,pairing_add,ih]

theorem pairing_binary (x y : K[X]) (p : ℕ → K) (n : ℕ) :
    pairing l (binary C n p x y) =
      ∑ i ∈ Finset.range (n+1), p i*pairing l (x^(n-i)*y^i) := by
  rw [binary,pairing_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,pairing_scale]

/-- A functional annihilates all but the first column of the sextic. -/
structure Separates (x y : K[X]) (l : ℕ → K) : Prop where
  first : pairing l (x^(6-0)*y^0) ≠ 0
  six : ∀ i : ℕ, i < 7 → i ≠ 0 → pairing l (x^(6-i)*y^i) = 0
  two : ∀ i : ℕ, i < 3 → pairing l (x^(2-i)*y^i) = 0

theorem Separates.refute {x y : K[X]} {p q : ℕ → K} (h : Separates x y l) (hp : p 0 ≠ 0)
    (hv : ∀ i < 14, (binary C 6 p x y-binary C 2 q x y).coeff i = 0) : False := by
  have he : pairing l (binary C 6 p x y-binary C 2 q x y) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hv i (Finset.mem_range.mp hi),mul_zero]
  rw [pairing_sub,pairing_binary,pairing_binary,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide : 0 < 6+1))
      (fun i hi hn => by rw [h.six i (Finset.mem_range.mp hi) hn,mul_zero]),
    Finset.sum_eq_zero (fun i hi => by rw [h.two i (Finset.mem_range.mp hi),mul_zero]),
    sub_zero] at he
  exact mul_ne_zero hp h.first he

def nearOne (a : K) : K[X] := (1+X)^5-1-C (5-a)*X

def nearZero (a : K) : K[X] := X^5-C a

end J2.ThreeEightyFour.TripleColumn
