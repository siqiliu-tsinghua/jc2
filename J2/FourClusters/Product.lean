module

public import J2.FourClusters.Moments
public import J2.Trace.Matrix
public import J2.GD.Jet.Theta

/-! # A finite Lagrange identity and the moment recurrence for the product of four factors -/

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

def product (ζ : Fin 4 → K[X]) := ∏ i, (y K-along (ζ i))

def cofactor (ζ : Fin 4 → K[X]) (i : Fin 4) :=
  ∏ j ∈ Finset.univ.erase i, (y K-along (ζ j))

theorem split_product (ζ : Fin 4 → K[X]) (i : Fin 4) :
    product ζ = (y K-along (ζ i))*cofactor ζ i :=
  (Finset.mul_prod_erase _ (fun j => y K-along (ζ j)) (Finset.mem_univ i)).symm

theorem root_product (ζ : Fin 4 → K[X]) (i : Fin 4) : atCurve (ζ i) (product ζ) = 0 := by
  rw [split_product ζ i]; simp

theorem monic_factors (ζ : Fin 4 → K[X]) (s : Finset (Fin 4)) :
    MonicY (∏ j ∈ s, (y K-along (ζ j))) s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty]
    exact ⟨by simpa using bound_C (axis 1) (1:K),by simpa using slice_y_pow (K := K) 0 0⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_comm]
    apply MonicY.mul _ ih
    refine ⟨(bound_y K _).sub ((along_bound _).mono (by decide)),?_⟩
    rw [slice_sub,slice_along]
    simpa using slice_y_pow (K := K) 1 1

theorem product_monic (ζ : Fin 4 → K[X]) : MonicY (product ζ) 4 := by
  simpa [product] using monic_factors ζ Finset.univ

theorem cofactor_monic (ζ : Fin 4 → K[X]) (i : Fin 4) : MonicY (cofactor ζ i) 3 := by
  simpa [cofactor,Finset.card_erase_of_mem] using monic_factors ζ (Finset.univ.erase i)

theorem measure (hu : Low U m) (ζ μ : Fin 4 → K[X]) (n : ℕ) :
    (∑ i, atCurve (ζ i) U * (ζ i^n*μ i)) =
      ∑ k ∈ Finset.range m, slice U k*moment ζ μ (k+n) := by
  conv_lhs => rw [Trace.expand hu]
  simp only [map_sum,map_mul,atCurve_along,map_pow,atCurve_y,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [moment,Finset.mul_sum,pow_add,mul_assoc]

theorem recurrence (ζ μ : Fin 4 → K[X]) (n : ℕ) :
    (∑ k ∈ Finset.range 5, slice (product ζ) k*moment ζ μ (k+n)) = 0 := by
  rw [← measure (show Low (product ζ) 5 from (product_monic ζ).bound)]
  simp [root_product]

theorem product_deriv (ζ : Fin 4 → K[X]) (i : Fin 4) :
    atCurve (ζ i) (pderiv 1 (product ζ)) = atCurve (ζ i) (cofactor ζ i) := by
  rw [split_product ζ i]
  simp [along_dy,y]

theorem cofactor_ne (h : Function.Injective (fun i => (ζ i).eval 0)) (i : Fin 4) :
    (atCurve (ζ i) (cofactor ζ i)).eval 0 ≠ 0 := by
  rw [cofactor,map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [map_sub,atCurve_y,atCurve_along,eval_sub]
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (h he).symm)

theorem diagonal (ζ μ : Fin 4 → K[X]) (i : Fin 4) :
    (∑ j, atCurve (ζ j) (cofactor ζ i)*μ j) =
      atCurve (ζ i) (pderiv 1 (product ζ))*μ i := by
  rw [product_deriv]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hj
  rw [cofactor,map_prod,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩),zero_mul]
  simp

end J2.FourClusters
