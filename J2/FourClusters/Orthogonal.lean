module

public import J2.FourClusters.Product

/-! # Orthogonality determines the product through order six -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

def mass (ζ μ : Fin 4 → K[X]) := (moment ζ μ 3).coeff 0

namespace Family

theorem initial (h : Family P Q J ξ ζ μ) (hk : k < 3) : Agree 7 (moment ζ μ k) 0 := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_zero]
  by_contra hn
  have := h.sparse k i hi hn
  omega

theorem third (h : Family P Q J ξ ζ μ) : Agree 7 (moment ζ μ 3) (C (mass ζ μ)) := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_C]
  split
  · subst i; rfl
  by_contra hn
  have := h.sparse 3 i hi hn
  omega

theorem lagrange (h : Family P Q J ξ ζ μ) (i : Fin 4) :
    Agree 7 (atCurve (ζ i) (pderiv 1 (product ζ))*μ i) (C (mass ζ μ)) := by
  have ht := measure (show Low (cofactor ζ i) 4 from (cofactor_monic ζ i).bound) ζ μ 0
  have hh (j : ℕ) (hj : j < 3) : Agree 7 (slice (cofactor ζ i) j*moment ζ μ j) 0 := by
    simpa only [mul_zero] using (GD.Agree.refl (slice (cofactor ζ i) j)).mul (h.initial hj)
  simp only [pow_zero,one_mul,add_zero,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    (cofactor_monic ζ i).top] at ht
  rw [← diagonal,ht]
  simpa only [zero_add] using (((hh 0 (by decide)).add (hh 1 (by decide))).add
    (hh 2 (by decide))).add h.third

theorem mass_ne (h : Family P Q J ξ ζ μ) : mass ζ μ ≠ 0 := by
  have ht := (h.lagrange 0).coeff (by decide : 0 < 7)
  rw [coeff_zero_eq_eval_zero,eval_mul,coeff_C_zero,product_deriv] at ht
  exact ht.symm.trans_ne (mul_ne_zero (cofactor_ne h.sep 0) (h.points 0).ne)

/-- Reading the equations in descending powers of Y forces all entries
outside the degree-four triangle or off the cubic grid to vanish. -/
theorem triangle (h : Family P Q J ξ ζ μ) (hk : k ≤ 4) (hi : i < 7)
    (hn : (slice (product ζ) k).coeff i ≠ 0) : i+k ≤ 4 ∧ i+k ≡ 4 [MOD 3] := by
  induction hd : 4-k using Nat.strong_induction_on generalizing k i with
  | h d ih =>
    by_cases ht : k = 4
    · rw [ht,(product_monic ζ).top,coeff_one] at hn
      split at hn
      · subst i; subst k; exact ⟨le_rfl,Nat.ModEq.refl _⟩
      exact (hn rfl).elim
    by_contra bad
    have he := congrArg (fun f : K[X] => f.coeff i) (recurrence ζ μ (3-k))
    simp only [finsetSum_coeff,coeff_zero] at he
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))] at he
    · have hc := ((GD.Agree.refl (slice (product ζ) k)).mul h.third).coeff hi
      rw [show k+(3-k) = 3 by omega,hc,coeff_mul_C] at he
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
    change (moment ζ μ (j+(3-k))).coeff v ≠ 0 at hr
    obtain ⟨h₁,h₂⟩ := h.sparse _ _ (by omega) hr
    obtain ⟨h₃,h₄⟩ := ih _ (by omega : 4-j < d) (by omega : j ≤ 4)
      (by omega : u < 7) hl rfl
    unfold Nat.ModEq at *
    omega

end Family

end J2.FourClusters
