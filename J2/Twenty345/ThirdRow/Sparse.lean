module

public import Mathlib.Tactic.ComputeDegree
public import J2.Twenty345.ThirdRow.Pole

/-! # High coefficients of the pole correction and the square of the column -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.ThirdRow
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {f F p W L : K[X]}
  {a b z J s α A : K} {P Q R : Plane K} {i j k n : ℕ}
variable {c : K}

def quintic (b : K) := X^5+C b
def column (b c : K) := (quintic b)^3*quintic c

omit [CharZero K] in
theorem high_pole (b c : K) :
    ∃ W : K[X], W.natDegree ≤ 28 ∧ pole (quintic b) (quintic c) =
      C (-125)*X^38+C (-25*(17*b+9*c))*X^33+W := by
  refine ⟨C (-25*(18*b^2+29*b*c+4*c^2))*X^28+
    C (-50*b*(b^2+13*b*c+6*c^2))*X^23+
    C (25*b^2*(7*b^2+6*b*c-8*c^2))*X^18+
    C (25*b^3*(3*b^2+19*b*c+8*c^2))*X^13+
    C (25*b^4*c*(7*b+12*c))*X^8+C (100*b^5*c^2)*X^3,?_,?_⟩
  · compute_degree!
  norm_num [pole,quintic,derivative_mul,derivative_pow,map_ofNat]
  ring

omit [CharZero K] in
theorem high_square (b c : K) :
    ∃ W : K[X], W.natDegree ≤ 25 ∧ column b c ^ 2 =
      C 1*X^40+C (2*(3*b+c))*X^35+C (15*b^2+12*b*c+c^2)*X^30+W := by
  refine ⟨C (2*b*(10*b^2+15*b*c+3*c^2))*X^25+
    C (5*b^2*(3*b^2+8*b*c+3*c^2))*X^20+
    C (2*b^3*(3*b^2+15*b*c+10*c^2))*X^15+
    C (b^4*(b^2+12*b*c+15*c^2))*X^10+
    C (2*b^5*c*(b+3*c))*X^5+C (b^6*c^2),?_,?_⟩
  · compute_degree!
  norm_num [column,quintic,map_ofNat]
  ring

omit [CharZero K] in
theorem column_degree (b c : K) : (column b c).natDegree = 20 := by
  have hq (d : K) : (quintic d).natDegree = 5 := by simp [quintic]
  have hn (d : K) : quintic d ≠ 0 := ne_zero_of_natDegree_gt (by rw [hq]; decide : 0 < (quintic d).natDegree)
  rw [column,natDegree_mul (pow_ne_zero _ (hn b)) (hn c),natDegree_pow,hq,hq]

end J2.Twenty345.ThirdRow
