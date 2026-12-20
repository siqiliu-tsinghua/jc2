module

public import J2.Five400.Product

/-! # The first nonzero moment and the five interpolation weights -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K] [IsAlgClosed K]


open FourClusters (atCurve atCurve_border)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

omit [CharZero K] [IsAlgClosed K]

def mass (ζ μ : Fin 5 → K[X]) := (moment ζ μ 4).coeff 0

namespace Family

theorem initial (h : Family ζ μ) (hk : k < 4) : Agree 6 (moment ζ μ k) 0 := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_zero]
  by_contra hn
  have := h.sparse k i hi hn
  omega

theorem fourth (h : Family ζ μ) : Agree 6 (moment ζ μ 4) (C (mass ζ μ)) := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_C]
  split
  · subst i; rfl
  by_contra hn
  have := h.sparse 4 i hi hn
  omega

theorem lagrange (h : Family ζ μ) (i : Fin 5) :
    Agree 6 (atCurve (ζ i) (pderiv 1 (product ζ))*μ i) (C (mass ζ μ)) := by
  have ht := measure (show Low (cofactor ζ i) 5 from (cofactor_monic ζ i).bound) ζ μ 0
  have hh (j : ℕ) (hj : j < 4) : Agree 6 (slice (cofactor ζ i) j*moment ζ μ j) 0 := by
    simpa only [mul_zero] using (GD.Agree.refl (slice (cofactor ζ i) j)).mul (h.initial hj)
  simp only [pow_zero,one_mul,add_zero,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    (cofactor_monic ζ i).top] at ht
  rw [← diagonal,ht]
  simpa only [zero_add] using ((((hh 0 (by decide)).add (hh 1 (by decide))).add
    (hh 2 (by decide))).add (hh 3 (by decide))).add h.fourth

theorem mass_ne (h : Family ζ μ) : mass ζ μ ≠ 0 := by
  have ht := (h.lagrange 0).coeff (by decide : 0 < 6)
  rw [coeff_zero_eq_eval_zero,eval_mul,coeff_C_zero,product_deriv] at ht
  exact ht.symm.trans_ne (mul_ne_zero (cofactor_ne h.sep 0) (h.ne 0))

/-- Reading the equations in descending powers of Y forces all entries
outside the degree-five triangle or off the grid modulo four to vanish. -/
theorem triangle (h : Family ζ μ) (hk : k ≤ 5) (hi : i < 6)
    (hn : (slice (product ζ) k).coeff i ≠ 0) : i+k ≤ 5 ∧ i+k ≡ 5 [MOD 4] := by
  induction hd : 5-k using Nat.strong_induction_on generalizing k i with
  | h d ih =>
    by_cases ht : k = 5
    · rw [ht,(product_monic ζ).top,coeff_one] at hn
      split at hn
      · subst i; subst k; exact ⟨le_rfl,Nat.ModEq.refl _⟩
      exact (hn rfl).elim
    by_contra bad
    have he := congrArg (fun f : K[X] => f.coeff i) (recurrence ζ μ (4-k))
    simp only [finsetSum_coeff,coeff_zero] at he
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))] at he
    · have hc := ((GD.Agree.refl (slice (product ζ) k)).mul h.fourth).coeff hi
      rw [show k+(4-k) = 4 by omega,hc,coeff_mul_C] at he
      exact mul_ne_zero hn h.mass_ne he
    intro j hj hjk
    rw [Finset.mem_range] at hj
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have ht : u+v = i := Finset.mem_antidiagonal.mp huv
    by_contra hne
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hne
    change (slice (product ζ) j).coeff u ≠ 0 at hl
    change (moment ζ μ (j+(4-k))).coeff v ≠ 0 at hr
    obtain ⟨h₁,h₂⟩ := h.sparse _ _ (by omega) hr
    obtain ⟨h₃,h₄⟩ := ih _ (by omega : 5-j < d) (by omega : j ≤ 5)
      (by omega : u < 6) hl rfl
    unfold Nat.ModEq at *
    omega

end Family

end J2.Five400
