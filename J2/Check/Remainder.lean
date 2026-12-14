module

public import J2.Check.Series
public import J2.Check.Modular

/-! # Checked quotient and remainder tables over a field of fixed characteristic -/

@[expose] public section
noncomputable section
namespace J2.Check
open Polynomial

namespace Series

def table (v : List Sum) : Series := fun i => v[i]?.getD []

def pow (a : Series) : ℕ → Series
  | 0 => const 1
  | k+1 => a.prod (pow a k)

def equation (p k : ℕ) (s : Series) :=
  (List.range (k+1)).all fun i => modZero p (s i)

/-- Test a proposed Euclidean division. The degree bound k applies to the dividend. -/
def division (p n k : ℕ) (t s : Series) (q r : List Sum) :=
  r.length ≤ n && equation p (max k (n+q.length))
    (s.diff ((t.prod (table q)).plus (table r)))

end Series

variable {K : Type*} [Field K] {σ : ℕ → K} {a b : Series}
  {A B : Polynomial K} {p n k : ℕ}

theorem ModelsCoeffs.pow (ha : ModelsCoeffs σ a A) (m : ℕ) :
    ModelsCoeffs σ (a.pow m) (A^m) := by
  induction m with
  | zero => simpa only [Series.pow,pow_zero,Int.cast_one,map_one] using ModelsCoeffs.const σ 1
  | succ m ih =>
    rw [Series.pow,pow_succ']
    exact ha.prod ih

def realize (σ : ℕ → K) (v : List Sum) : Polynomial K :=
  ∑ i ∈ Finset.range v.length, C (eval σ (Series.table v i))*X^i

theorem ModelsCoeffs.table (σ : ℕ → K) (v : List Sum) :
    ModelsCoeffs σ (.table v) (realize σ v) := by
  intro i
  rw [realize,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  next h => rw [Series.table,List.getElem?_eq_none (by omega)]; rfl

theorem realize_lt (σ : ℕ → K) {v : List Sum} (hn : 0 < n) (hv : v.length ≤ n) :
    (realize σ v).natDegree < n := by
  suffices (realize σ v).natDegree ≤ n-1 by omega
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [← ModelsCoeffs.table,Series.table,List.getElem?_eq_none (by omega)]
  rfl

theorem realize_le (σ : ℕ → K) (v : List Sum) : (realize σ v).natDegree ≤ v.length :=
  Nat.le_of_lt_succ (realize_lt σ (Nat.succ_pos _) (Nat.le_succ _))

variable [CharP K p]

theorem ModelsCoeffs.equation (ha : ModelsCoeffs σ a A) (hd : A.natDegree ≤ k)
    (he : a.equation p k = true) : A = 0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ k
  · rw [← ha]
    exact eval_modZero (List.all_eq_true.mp he i (List.mem_range.mpr (by omega)))
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem ModelsCoeffs.division (ha : ModelsCoeffs σ a A) (hb : ModelsCoeffs σ b B)
    (ht : A.natDegree ≤ n) (hs : B.natDegree ≤ k) {q r : List Sum}
    (he : Series.division p n k a b q r = true) :
    A ∣ B-realize σ r ∧ r.length ≤ n := by
  rw [Series.division,Bool.and_eq_true,decide_eq_true_eq] at he
  have hz := hb.diff ((ha.prod (ModelsCoeffs.table σ q)).plus (ModelsCoeffs.table σ r))
  have heq := hz.equation ((natDegree_sub_le ..).trans (max_le_max hs
    ((natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add ht (realize_le σ q)))
      ((realize_le σ r).trans (he.1.trans (Nat.le_add_right ..))))))) he.2
  exact ⟨⟨realize σ q,by rw [sub_eq_zero.mp heq,add_sub_cancel_right]⟩,he.1⟩

end J2.Check
