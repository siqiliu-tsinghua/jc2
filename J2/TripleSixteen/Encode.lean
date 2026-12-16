module

public import J2.TripleSixteen.Angle

/-! # Reading the normalized coefficients as independent variables -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Check

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}
variable {σ : ℕ → K} {xs : List Check.Sum}

theorem read_table (hd : A.natDegree = n) (hl : xs.length ≤ n+1)
    (hc : ∀ i ≤ n, Check.eval σ (Series.table xs i) = A.coeff i) :
    ModelsCoeffs σ (.table xs) A := by
  intro i
  by_cases hi : i ≤ n
  · exact hc i hi
  rw [Series.table,List.getElem?_eq_none (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  rfl

theorem read_scalar {x : ℕ} (hx : value σ x = J) :
    ModelsCoeffs σ (.table [[(x,1)]]) (C J) := by
  apply read_table (natDegree_C J) (by simp)
  intro i hi
  obtain rfl : i = 0 := by omega
  simp [Series.table,Check.eval,hx]

theorem top_one (hm : A.Monic) (hd : A.natDegree = n) : A.coeff n = 1 := by
  rw [← hd,coeff_natDegree,hm.leadingCoeff]

theorem pure_power (hm : A.Monic) (hd : A.natDegree = n)
    (hz : ∀ i < n, A.coeff i = 0) : A = X^n := by
  ext i
  rw [coeff_X_pow]
  rcases lt_trichotomy i n with h|h|h
  · rw [ite_eq_right (by omega),hz i h]
  · subst i
    simp [top_one hm hd]
  rw [ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

end J2.TripleSixteen
