module

public import J2.SevenEight.Inputs
import J2.Approx.Lift
import J2.SevenEight.Missing

/-! # The 7:8 triple-root jet satisfies the angular rows from degree 320 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Polynomial SevenEight

variable {K : Type*} [Field K]
    {f g A B R S F G : K[X]} {a b c d u v J x y z t : K} {n : ℕ}

open Check

theorem wing (hf : f.coeff 0 = 1) (hd : f.natDegree+2 = n) :
    Wing n (vertical (reflect n f)) := by
  constructor
  · rw [← show dir 1 1 = ordinary by funext i; simp [dir,ordinary]]
    exact (Approx.vertical_bound _).mono
      (by exact_mod_cast (natDegree_reflect_le.trans (max_le le_rfl (by omega)) :
        (reflect n f).natDegree ≤ n))
  · rw [← slice_coeff,slice_vertical,coeff_C,ite_eq_left rfl,coeff_reflect,
      revAt_le le_rfl,Nat.sub_self,hf]
  · intro i j hj
    rw [← slice_coeff,slice_vertical,coeff_C]
    split
    · rw [coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
    rfl
  rw [← slice_coeff,slice_vertical,coeff_C,ite_eq_right (by omega)]

theorem encode (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree = 5) (dg : g.natDegree = 6)
    (he : GD.theta 8 7 f g = C a*X^11) :
    ∃ σ : ℕ → K, Solution σ cornerRows ∧ value σ (code 7 0 6) = f.coeff 1 ∧
      value σ (code 7 0 2) ≠ 0 ∧ value σ lead = a := by
  let P := vertical (reflect 7 f)
  let Q := vertical (reflect 8 g)
  let σ := inputs P Q a 0 0 0 0 0 0
  have hp : Represents σ (grid 7) P :=
    (wing hf (by omega)).grid_ok read_p (by omega)
  have hq : Represents σ (grid 8) Q := (wing hg (by omega)).grid_ok read_q
    (by intro; simp [← slice_coeff,slice_vertical])
  refine ⟨σ,?_,?_,?_,read_lead⟩
  · have ht := GD.reflect_theta (p:=f) (q:=g) (i:=7) (j:=8) (by omega) (by omega)
      (m:=8) (n:=7) (by decide)
    rw [he,reflect_C_mul_X_pow,show revAt (7+8) 11 = 4 by decide,GD.theta_eq] at ht
    have hj : border (y K*localJac 7 8 P Q) = C a*X^4 := by
      rw [map_mul,border_y,border_localJac]
      simp only [P,Q,border_vertical]
      push_cast at ht ⊢
      linear_combination -ht
    intro _ j
    have hh := local_row hp hq 7 8 0 j
    rw [entry,← border_coeff,hj,coeff_C_mul_X_pow] at hh
    rw [cornerRows,row_append,hh]
    have hl : value σ lead = a := read_lead
    by_cases h : j = 4 <;> simp [h,rowValue,hl,value_one]
  · unfold σ
    rw [read_p _ _ (by decide) (by decide),← slice_coeff,slice_vertical,
      coeff_C,ite_eq_left rfl,coeff_reflect]
    rfl
  unfold σ
  rw [read_p _ _ (by decide) (by decide),← slice_coeff,slice_vertical,
    coeff_C,ite_eq_left rfl,coeff_reflect,show revAt 7 2 = 5 by decide,← df,coeff_natDegree,
    leadingCoeff_ne_zero]
  exact Good.ne_zero hf

theorem nonzero [CharP K 47] (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1)
    (df : f.natDegree = 5) (dg : g.natDegree = 6)
    (he : GD.theta 8 7 f g = C a*X^11) : f.coeff 1 ≠ 0 := by
  obtain ⟨_,h,h₁,h₂,_⟩ := encode hf hg df dg he
  rw [← h₁]
  exact Corner.first_ne h h₂

end J2.ThreeNinetyFive.Seventh
