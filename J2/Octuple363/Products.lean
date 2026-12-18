module

public import J2.Octuple363.Levels

/-! # Bilinear identities in the auxiliary power and quotient tables -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

namespace Verify
open Check (value value_one value_mul value_prime)
open Check.Packed
variable {K : Type*} [Field K] {σ : ℕ → K} {T : Charts K}
  {A B C : Expr} {u v : K} {m i j n : ℕ} {p q : Codes}


def slotProduct (D : Data) (a b k m : ℕ) (skip : Bool) :=
  total (k+1) fun i => total (m+1) fun j =>
    if skip ∧ i+j = 0 then []
    else mul (slot D a i j) (slot D b (k-i) (m-j))

def productTest (D : Data) (t k m : ℕ) :=
  if t ≤ 10 then
    minus (slot D t k m) (slotProduct D (pair t).1 (pair t).2 k m false)
  else
    minus (merge (slotProduct D (t-8) t k m true) (slot D t k m)) (slot D (t-4) k m)

def testProducts (d : ℕ) (D : Data) (t i j : ℕ) (w : ℕ → ℕ → Codes) :=
  (List.range' i j).all fun m => (List.range 6).all fun k =>
    if Cell t k m then valid d (productTest D t k m) (w k m) else true

def rest (T : Charts K) (a b k m : ℕ) (skip : Bool) :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (m+1),
    if skip ∧ i+j = 0 then 0 else T a i j * T b (k-i) (m-j)

def ChartFits (T : Charts K) (D : Data) (t : ℕ) := ∀ k m, m ≤ 6 → Fits T D t k m

def Products (T : Charts K) (D : Data) (t : ℕ) := ∀ r ≤ t, ChartFits T D r

variable {a b t k d : ℕ} {D : Data} {skip : Bool}

theorem rest_all (T : Charts K) (a b k m : ℕ) :
    rest T a b k m false = productRow (T a) (T b) k m := by
  simp [rest,productRow,Fold.row,Fold.coeffs]

theorem rest_skip (T : Charts K) (a b k m : ℕ) (ha : T a 0 0 = 1) :
    rest T a b k m true + T b k m = productRow (T a) (T b) k m := by
  have he : T b k m = ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (m+1),
      if i+j = 0 then T a i j*T b (k-i) (m-j) else 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp [ha]
      intro j _ hj; rw [ite_eq_right (by omega)]
    intro i _ hi
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega))
  conv_lhs => rhs; rw [he]
  rw [← rest_all,rest,rest,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hx : i+j = 0 <;> simp only [true_and,Bool.false_eq_true,false_and,hx,ite_true,ite_false,zero_add,add_zero]

theorem slotProduct_ok (ha : ChartFits T D a) (hm : m ≤ 6)
    (hb : ∀ i j, (skip = true → i+j < k+m) → j ≤ 6 → Fits T D b i j) :
    Holds (assign T) (slotProduct D a b k m skip) (rest T a b k m skip) := by
  unfold slotProduct rest
  apply total_ok
  intro i hi
  apply total_ok
  intro j hj
  split
  · exact rfl
  rename_i he
  exact (ha i j (by omega)).mul (hb _ _ (by intro h; simp [h] at he; omega) (by omega))

theorem prod_cell (ht : 2 ≤ t) (hu : t ≤ 14) (hc : Cell t k m) : k < 6 := by
  unfold Cell Cut at hc
  split_ifs at hc <;> omega

def Verified (d : ℕ) (D : Data) (t : ℕ) := ∀ k m, m ≤ 6 → Cell t k m →
  ∃ q : Codes, valid d (productTest D t k m) q = true

theorem chunk {w : ℕ → ℕ → Codes} (ht : 2 ≤ t) (hu : t ≤ 14)
    (h : testProducts d D t i j w = true)
    (hl : i ≤ m) (hh : m < i+j) (hc : Cell t k m) :
    ∃ q : Codes, valid d (productTest D t k m) q = true := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range'_1.mpr ⟨hl,hh⟩))
    _ (List.mem_range.mpr (prod_cell ht hu hc))
  rw [ite_eq_left hc] at he
  exact ⟨_,he⟩

end Verify

end J2.Octuple363
