module

public import J2.Five400.Orthogonal
public import J2.FourClusters.Quartic

/-! # The monic quintic supported in total degrees one and five -/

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

open FourClusters (curve_congr dy_congr)

omit [CharZero K] [IsAlgClosed K]

def cut6 (U : Plane K) :=
  ∑ d ∈ U.support.filter (fun d => d 0 < 6), MvPolynomial.monomial d (U.coeff d)

theorem cut6_coeff (U : Plane K) (d : Exponent) :
    (cut6 U).coeff d = if d 0 < 6 then U.coeff d else 0 := by
  rw [cut6,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter,
    MvPolynomial.mem_support_iff]
  by_cases he : U.coeff d = 0 <;> simp [he]

theorem cut6_congr (U : Plane K) : x K^6 ∣ cut6 U-U := by
  apply x_pow_dvd
  intro d hd
  by_contra! he
  apply MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sub,cut6_coeff,ite_eq_left he,sub_self]

structure Quintic (U : Plane K) (ζ μ : Fin 5 → K[X]) : Prop where
  monic : MonicY U 5
  band : Band U 5
  fits : ∀ i, X^6 ∣ atCurve (ζ i) U
  slope : ∀ i, Agree 6 (atCurve (ζ i) (pderiv 1 U)*μ i) (C (mass ζ μ))

theorem Family.quintic (h : Family ζ μ) : ∃ U, Quintic U ζ μ := by
  let U := product ζ
  have hm := product_monic ζ
  have hu : MonicY (cut6 U) 5 := by
    constructor
    · intro d hd
      apply hm.bound d
      rw [MvPolynomial.mem_support_iff,cut6_coeff] at hd
      split at hd
      · exact MvPolynomial.mem_support_iff.mpr hd
      exact (hd rfl).elim
    rw [← hm.top]
    ext i
    rw [slice_coeff,entry,cut6_coeff,idx_left]
    split
    · rw [slice_coeff,entry]
    rw [hm.top,coeff_one,ite_eq_right (by omega)]
  have hh (d : Exponent) (hd : d ∈ (cut6 U).support) :
      d 0+d 1 ≤ 5 ∧ d 0+d 1 ≡ 5 [MOD 4] := by
    have he := hu.bound _ hd
    rw [wt_axis] at he
    rw [MvPolynomial.mem_support_iff,cut6_coeff] at hd
    split at hd <;> rename_i hl
    · apply h.triangle (by omega) hl
      rw [slice_coeff,entry,idx_eta]
      exact hd
    exact (hd rfl).elim
  refine ⟨cut6 U,hu,⟨?_,?_⟩,?_,?_⟩
  · intro d hd
    rw [wt_dir,mul_one,mul_one]
    exact_mod_cast (hh d hd).1
  · intro d hd
    have := (hh d hd).2
    unfold Nat.ModEq at this
    norm_num
    omega
  · intro i
    apply (curve_congr (cut6_congr U) (ζ i)).dvd
    rw [show U = product ζ from rfl,root_product]
    exact dvd_zero _
  intro i
  exact ((curve_congr (dy_congr (cut6_congr U)) (ζ i)).mul (.refl _)).trans (h.lagrange i)

end J2.Five400
