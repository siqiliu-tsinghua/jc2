module

public import J2.Five400.Taylor
public import J2.Trace.Matrix

/-! # The product of the five centres and its moment recurrence -/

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


open FourClusters (atCurve atCurve_border atCurve_y atCurve_along)
open MvPolynomial (pderiv)
open GD (Agree)

variable {M : Plane K → K[X]}


variable {o : Fin 5 → Point K} {b₀ : Point K}
    {ζ μ η : Fin 5 → K[X]} {ξ : Fin 5 → K}

def moment (ζ μ : Fin 5 → K[X]) (n : ℕ) := ∑ i, ζ i^n*μ i

structure Family (ζ μ : Fin 5 → K[X]) : Prop where
  sep : Function.Injective (fun i => (ζ i).eval 0)
  ne : ∀ i, (μ i).eval 0 ≠ 0
  sparse : ∀ n j, j < 6 → (moment ζ μ n).coeff j ≠ 0 → j+4 ≤ n ∧ j+4 ≡ n [MOD 4]

abbrev centres (o : Fin 5 → Point K) (i : Fin 5) := (o i).p
abbrev weights (o : Fin 5 → Point K) (i : Fin 5) := (o i).μ 1

theorem Atlas.moment_eq (h : Atlas P Q R f l J M o) (hj : j < 6) (n : ℕ) :
    (moment (centres o) (weights o) n).coeff j = (M (y K^n)).coeff (25+j) := by
  rw [h.sum (by omega) (by intro he; omega),moment,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := ((h.sites i).res.constant_order (o i).p (y K^n)).coeff hj
  rw [map_pow (atCurve _),FourClusters.atCurve_y] at he
  exact he.symm

theorem Atlas.family (h : Atlas P Q R f l J M o) : Family (centres o) (weights o) :=
  ⟨h.sep,fun i => (h.sites i).ne h.data.jn,fun n j hj hn =>
    h.sparse (h.res 512) (by omega : j < 12) (by rwa [← h.moment_eq hj])⟩

omit [CharZero K] [IsAlgClosed K]

def product (ζ : Fin 5 → K[X]) := ∏ i, (y K-along (ζ i))

def cofactor (ζ : Fin 5 → K[X]) (i : Fin 5) :=
  ∏ j ∈ Finset.univ.erase i, (y K-along (ζ j))

theorem split_product (ζ : Fin 5 → K[X]) (i : Fin 5) :
    product ζ = (y K-along (ζ i))*cofactor ζ i :=
  (Finset.mul_prod_erase _ (fun j => y K-along (ζ j)) (Finset.mem_univ i)).symm

theorem root_product (ζ : Fin 5 → K[X]) (i : Fin 5) : atCurve (ζ i) (product ζ) = 0 := by
  rw [split_product ζ i]; simp

theorem monic_factors (ζ : Fin 5 → K[X]) (s : Finset (Fin 5)) :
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

theorem product_monic (ζ : Fin 5 → K[X]) : MonicY (product ζ) 5 := by
  simpa [product] using monic_factors ζ Finset.univ

theorem cofactor_monic (ζ : Fin 5 → K[X]) (i : Fin 5) : MonicY (cofactor ζ i) 4 := by
  simpa [cofactor,Finset.card_erase_of_mem] using monic_factors ζ (Finset.univ.erase i)

theorem measure (hu : Low U m) (ζ μ : Fin 5 → K[X]) (n : ℕ) :
    (∑ i, atCurve (ζ i) U * (ζ i^n*μ i)) =
      ∑ k ∈ Finset.range m, slice U k*moment ζ μ (k+n) := by
  conv_lhs => rw [Trace.expand hu]
  simp only [map_sum,map_mul,atCurve_along,map_pow,atCurve_y,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [moment,Finset.mul_sum,pow_add,mul_assoc]

theorem recurrence (ζ μ : Fin 5 → K[X]) (n : ℕ) :
    (∑ k ∈ Finset.range 6, slice (product ζ) k*moment ζ μ (k+n)) = 0 := by
  rw [← measure (show Low (product ζ) 6 from (product_monic ζ).bound)]
  simp [root_product]

theorem product_deriv (ζ : Fin 5 → K[X]) (i : Fin 5) :
    atCurve (ζ i) (pderiv 1 (product ζ)) = atCurve (ζ i) (cofactor ζ i) := by
  rw [split_product ζ i]
  simp [along_dy,y]

theorem cofactor_ne (h : Function.Injective (fun i => (ζ i).eval 0)) (i : Fin 5) :
    (atCurve (ζ i) (cofactor ζ i)).eval 0 ≠ 0 := by
  rw [cofactor,map_prod,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [map_sub,atCurve_y,atCurve_along,eval_sub]
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (h he).symm)

theorem diagonal (ζ μ : Fin 5 → K[X]) (i : Fin 5) :
    (∑ j, atCurve (ζ j) (cofactor ζ i)*μ j) =
      atCurve (ζ i) (pderiv 1 (product ζ))*μ i := by
  rw [product_deriv]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hj
  rw [cofactor,map_prod,Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩),zero_mul]
  simp

end J2.Five400
