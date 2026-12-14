module

public import J2.Ninefold.Series

/-! # Checking both residue representatives against the actual square root -/

@[expose] public section
noncomputable section
namespace J2.Ninefold
open Polynomial GD

open scoped Classical

variable {K : Type*} [Field K] {f g u P Q : Polynomial K} {L : K}
    {i j k n : ℕ}
open Good

def binom (n : ℕ) (c : ℤ) (i : ℕ) := (n.choose i:ℤ)*c^i

theorem rows_binom (n : ℕ) (c : ℤ) :
    Rows ((1+C (c:K)*X)^n) (binom n c) := by
  intro i _
  have he := coeff_dilate (c:K) ((1+X)^n) i
  rw [map_pow,map_add,map_one,dilate_X,coeff_one_add_X_pow] at he
  simpa [binom] using he

theorem rows_eight : Rows (eight (1:K)) (conv (binom 8 1) (binom 1 2)) := by
  simpa [eight] using (rows_binom (K := K) 8 1).mul (rows_binom 1 2)

theorem rows_five : Rows (five (1:K)) (binom 5 2) := by
  simpa [five] using rows_binom (K := K) 5 2

variable [CharP K 11]

theorem compare_rows {a b : ℕ → ℤ} (ha : Rows f a) (hb : Rows g b) (hn : n ≤ 22)
    (hc : ∀ i : Fin n, (a i-b i)%11 = 0) : Agree n f g := by
  refine Agree.of_coeff fun i hi => ?_
  rw [ha _ (hi.trans_le hn),hb _ (hi.trans_le hn),← sub_eq_zero,← Int.cast_sub,
    CharP.intCast_eq_zero_iff _ 11]
  exact Int.dvd_of_emod_eq_zero (hc ⟨i,hi⟩)

theorem square_eight : Agree 10 ((series kEight : Polynomial K)^2) (eight 1) := by
  rw [sq]
  exact compare_rows ((coeff_series kEight).mul (coeff_series kEight))
    rows_eight (by decide) (by decide +kernel)

theorem square_five : Agree 22 ((series kFive : Polynomial K)^2) (five 1) :=
  compare_rows sq_rows rows_five le_rfl (by decide +kernel)

theorem two_ne : (2:K) ≠ 0 := by
  rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 11]; decide

theorem Root.eight (h : Root u f g) (hf : f = Ninefold.eight 1) {i : ℕ} (hi : i < 10) :
    u.coeff i = (kEight i:K) := by
  subst f
  have hh := h.compare square_eight (by decide)
    (by rw [coeff_series _ _ (by decide)]; simp [kEight]) two_ne
  rw [hh.coeff hi,coeff_series _ _ (by omega)]

theorem Root.five (h : Root u f g) (hf : f = Ninefold.five 1) {i : ℕ} (hi : i < 22) :
    u.coeff i = (kFive i:K) := by
  subst f
  have hh := h.compare square_five le_rfl
    (by rw [coeff_series _ _ (by decide)]; simp [kFive]) two_ne
  rw [hh.coeff hi,coeff_series _ _ hi]

end J2.Ninefold
