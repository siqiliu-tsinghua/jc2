module

public import J2.ThreeEightyNine.EightMoments
public import J2.Univariate.Cauchy

/-! # Polynomial numerators of the first three positive rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

/-- Coefficient of the moment of a polynomial at order i. -/
def row (T : ℕ → Plane K) (i : ℕ) : K[X] →ₗ[K] K :=
  Moment.functional (fun j => entry (T j) i 65)

omit [CharZero K] [IsAlgClosed K] in
theorem row_pow (T : ℕ → Plane K) (i j : ℕ) :
    row T i (X^j) = entry (T j) i 65 := Moment.functional_pow _ _

/-- The candidate denominator on row 3+r is F^(1+3r). -/
def numer (T : ℕ → Plane K) (F : K[X]) (r : ℕ) :=
  Moment.numerator (row T (3+r)) (F^(1+3*r))

omit [CharZero K] [IsAlgClosed K] in
theorem read_row (hT : Rows P Q T) (i : ℕ) (G : K[X]) :
    ∃ H : K[X], Read P (vertical G * Q) P 66 30 H ∧ H.coeff i = row T i G := by
  induction G using Polynomial.induction_on' with
  | add A B hA hB =>
    obtain ⟨V,hV,hV'⟩ := hA
    obtain ⟨W,hW,hW'⟩ := hB
    rw [map_add,add_mul,map_add]
    exact ⟨_,hV.add hW,by rw [coeff_add,hV',hW']⟩
  | monomial j c =>
    have hv : Read P (y K^j*Q) P 66 30 (slice (T j) 65) :=
      ⟨_,(hT j).forward _,rfl⟩
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,vertical_X,vertical_C,mul_assoc]
    refine ⟨_,hv.scale c,?_⟩
    rw [coeff_C_mul,slice_coeff,← smul_eq_C_mul,map_smul,row_pow,smul_eq_mul]

namespace Three

theorem degrees (g : Three P Q R T f J p n) {F : K[X]}
    (hm : F.Monic) (hf : F.natDegree = 3) :
    ∃ A ≠ (0:K), ∀ r : ℕ, (numer T F r).natDegree = (9-p)*r ∧
      (numer T F r).leadingCoeff = A^r * entry (T 2) 3 65 := by
  obtain ⟨A,hA,he⟩ := g.diagonal
  refine ⟨A,hA,?_⟩
  intro r
  have hd : (F^(1+3*r)).natDegree = (9-p)*r+(p*r+2)+1 := by
    rw [natDegree_pow,hf]
    rcases g.remaining with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hh : ∀ j < p*r+2, row T (3+r) (X^j) = 0 := by
    intro j hj
    rw [row_pow]
    exact not_ne_iff.mp (fun h => hj.not_ge (g.support h))
  have hv := Moment.numerator_top _ (hm.pow _) hd hh
    (by rw [row_pow,he]; exact mul_ne_zero (pow_ne_zero _ hA) g.seed)
  rwa [row_pow,he] at hv

end Three

end J2.ThreeEightyNine.Eights
