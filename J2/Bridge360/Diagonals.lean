module

public import J2.Seventeen.Normal
public import J2.Seventeen.Finite

/-! # Geometric ratios on the diagonals of a finite residue table -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {D : ℕ → K[X]} {g : K[X]} {n i j k : ℕ}

def diagonal (D : ℕ → K[X]) (j : ℕ) : K[X] :=
  ∑ n ∈ Finset.range 10, C ((D (j+n)).coeff n) * X^n

theorem diagonal_coeff (D : ℕ → K[X]) (j : ℕ) (hn : n < 10) :
    (diagonal D j).coeff n = (D (j+n)).coeff n := by
  simp [diagonal,finsetSum_coeff,hn]

private def step (D : ℕ → K[X]) (g : K[X]) (i : ℕ) : K[X] :=
  ∑ p ∈ Finset.range 10, C (g.coeff p)*(diagonal D (i+p)*X^p)

private theorem next (h : ∀ j ≤ 14, X^10 ∣ D (j+1) - g * D j)
    (hn : n < 10) (hi : i+n ≤ 14) :
    (diagonal D (i+1)).coeff n = (step D g i).coeff n := by
  have ht := X_pow_dvd_iff.mp (h (i+n) hi) _ hn
  rw [coeff_sub,sub_eq_zero,Seventeen.convolution] at ht
  rw [diagonal_coeff D _ hn,show i+1+n = i+n+1 by omega,ht,step,finsetSum_coeff]
  refine (Finset.sum_congr (s₂ := Finset.range (n+1)) rfl ?_).trans
    (Finset.sum_subset (Finset.range_mono hn) ?_)
  · intro p hp
    rw [Finset.mem_range] at hp
    rw [coeff_C_mul,coeff_mul_X_pow',ite_eq_left (by omega),diagonal_coeff D _ (by omega),
      show i+p+(n-p) = i+n by omega]
  · intro p _ hp
    rw [Finset.mem_range] at hp
    rw [coeff_C_mul,coeff_mul_X_pow',ite_eq_right (by omega),mul_zero]

private theorem shift (h : ∀ j ≤ 14, X^10 ∣ D (j+1) - g * D j)
    (hn : n < 10) (hi : i+n ≤ 14) (v : K[X]) :
    (diagonal D (i+1)*v).coeff n = (step D g i*v).coeff n := by
  rw [Seventeen.convolution,Seventeen.convolution]
  refine Finset.sum_congr rfl ?_
  intro p hp
  rw [Finset.mem_range] at hp
  rw [next h (by omega : p < 10) (by omega : i+p ≤ 14)]

/-- The geometric ratio may depend on X. Moving a single step along the
diagonals then introduces shifts of size p at strictly lower coefficients. -/
theorem balance (h : ∀ j ≤ 14, X^10 ∣ D (j+1) - g * D j)
    (hn : n < 10) (ht : i+j+k+n ≤ 14) :
    (diagonal D (i+k)*diagonal D j).coeff n =
      (diagonal D i*diagonal D (j+k)).coeff n := by
  induction n using Nat.strong_induction_on generalizing i j k with
  | h n ih =>
    induction k generalizing i j with
    | zero => rfl
    | succ k hk =>
      rw [← Nat.add_assoc,← Nat.add_assoc j,show j+k+1 = j+1+k by omega,
        ← hk (i := i) (j := j+1) (by omega),mul_comm (diagonal D (i+k)) (diagonal D (j+1)),
        shift h hn (by omega),shift h hn (by omega)]
      simp only [step,Finset.sum_mul,finsetSum_coeff]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [show ∀ u v : K[X], C (g.coeff p)*(u*X^p)*v =
          C (g.coeff p)*(u*v)*X^p from fun u v => by ring,
        show ∀ u v : K[X], C (g.coeff p)*(u*X^p)*v =
          C (g.coeff p)*(u*v)*X^p from fun u v => by ring,
        coeff_mul_X_pow',coeff_mul_X_pow']
      split
      · next hp =>
          rw [coeff_C_mul,coeff_C_mul,mul_comm (diagonal D (j+p))]
          by_cases he : p = 0
          · subst p; rfl
          rw [ih (n-p) (by omega) (i := i+k) (j := j) (k := p) (by omega) (by omega)]
      · rfl

end J2.Bridge360
