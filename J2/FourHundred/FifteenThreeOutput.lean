module

public import J2.FourHundred.FifteenThreeBoard

/-! # The five rows of the displaced quartic -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

/-- Exactly the information used from the translated quartic. -/
structure Output (P : Plane K) (J : K) : Prop where
  above : ∀ n : ℕ, 4 < n → slice P n = 0
  four : slice P 4 = C J
  three : (slice P 3).natDegree ≤ 3
  two : (slice P 2).natDegree = 6
  one : (slice P 1).natDegree ≤ 9
  constant : (slice P 0).natDegree = 12

private def row3 (g f : K[X]) := 4*f+C (g.coeff 3)*X
private def row2 (g f : K[X]) :=
  6*f^2+(3*C (g.coeff 3)*X*f+C (g.coeff 2)*X^3)
private def row1 (g f : K[X]) :=
  4*f^3+3*C (g.coeff 3)*X*f^2+2*C (g.coeff 2)*X^3*f+C (g.coeff 1)*X^5
private def row0 (g f : K[X]) :=
  f^4+(C (g.coeff 3)*X*f^3+C (g.coeff 2)*X^3*f^2+C (g.coeff 1)*X^5*f+C (g.coeff 0)*X^7)

private theorem rows (g f : K[X]) :
    quartic g (y K+along f) = y K^4 + along (row3 g f)*y K^3 +
      along (row2 g f)*y K^2 + along (row1 g f)*y K^1 + along (row0 g f)*y K^0 := by
  simp only [quartic,row3,row2,row1,row0,map_add,map_mul,map_pow,along_X,along_C,map_ofNat]
  ring

theorem Board.output [CharZero K] (h : Board P Q g f J) : Output (localJac 3 5 P Q) J := by
  have hf := h.degree
  have hj := h.nonzero
  have h₂ : (row2 g f).natDegree = 6 := by
    have ht : (3*C (g.coeff 3)*X*f+C (g.coeff 2)*X^3).natDegree ≤ 4 := by
      compute_degree; omega
    have he : (6*f^2).natDegree = 6 := by
      rw [natDegree_mul (by norm_num) (pow_ne_zero _ (ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree))),
        natDegree_pow,hf]
      norm_num
    rw [row2,natDegree_add_eq_left_of_natDegree_lt (by omega),he]
  have h₀ : (row0 g f).natDegree = 12 := by
    have ht : (C (g.coeff 3)*X*f^3+C (g.coeff 2)*X^3*f^2+
        C (g.coeff 1)*X^5*f+C (g.coeff 0)*X^7).natDegree ≤ 10 := by
      compute_degree; omega
    have he : (f^4).natDegree = 12 := by rw [natDegree_pow,hf]
    rw [row0,natDegree_add_eq_left_of_natDegree_lt (by omega),he]
  rw [h.equation,rows]
  constructor
  · intro n hn
    simp only [slice_scale,slice_add,slice_along_mul,slice_y_pow]
    simp [show 0 ≠ n by omega,show 1 ≠ n by omega,show 2 ≠ n by omega,
      show 3 ≠ n by omega,show 4 ≠ n by omega]
  all_goals simp only [slice_scale,slice_add,slice_along_mul,slice_y_pow]
  all_goals norm_num [natDegree_C_mul hj,h₂,h₀]
  · unfold row3
    compute_degree; omega
  · unfold row1
    compute_degree; omega

end J2.FourHundred.FifteenThree
