module

public import J2.Sixteen380.Minor
public import J2.Minors.Reflect
public import J2.PowerTrace.Budget
public import J2.Residue.FirstWidth
public import J2.Residue.RationalSharp

/-! # The three pairs of rows in the sixth Hankel determinant -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R S H : Plane K} {f g A B l : K[X]}
    {J u v z : K} {i j : ℕ}

private theorem vanish_pair {a b c x y : K} (hn : a*c-b*b ≠ 0)
    (hx : a*x+b*y = 0) (hy : b*x+c*y = 0) : x = 0 ∧ y = 0 := by
  constructor <;> apply mul_left_cancel₀ hn
  · linear_combination c*hx-b*hy
  linear_combination a*hy-b*hx

def signal (u : K) (l : K[X]) (i : ℕ) := if 3 ∣ i then u*l.coeff (4+i/3) else 0

theorem det_nonzero (hu : u ≠ 0) (h₅ : firstMinor l ≠ 0) (h₆ : Eleven375.minor l ≠ 0) :
    (Matrix.of fun i j : Fin 6 => signal u l (i.val+j.val)).det ≠ 0 := by
  intro he
  obtain ⟨v,hv,hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have h (i : Fin 6) := congrFun hh i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,signal] at h0 h1 h2 h3 h4 h5
  simp only [mul_assoc,← mul_add,mul_eq_zero,hu,false_or] at h0 h1 h2 h3 h4 h5
  obtain ⟨w0,w3⟩ := vanish_pair h₅ h0 h3
  obtain ⟨w2,w5⟩ := vanish_pair h₆ h1 h4
  obtain ⟨w1,w4⟩ := vanish_pair h₆ h2 h5
  apply hv
  funext i
  fin_cases i <;> assumption

end J2.Sixteen380
