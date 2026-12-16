module

public import J2.FourClusters.Orthogonal

/-! # The monic quartic weight in the original polynomial chart -/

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

def cut7 (U : Plane K) :=
  ∑ d ∈ U.support.filter (fun d => d 0 < 7), MvPolynomial.monomial d (U.coeff d)

theorem cut7_coeff (U : Plane K) (d : Exponent) :
    (cut7 U).coeff d = if d 0 < 7 then U.coeff d else 0 := by
  rw [cut7,MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_filter,
    MvPolynomial.mem_support_iff]
  by_cases he : U.coeff d = 0 <;> simp [he]

theorem cut7_congr (U : Plane K) : x K^7 ∣ cut7 U-U := by
  apply x_pow_dvd
  intro d hd
  by_contra! he
  apply MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_sub,cut7_coeff,ite_eq_left he,sub_self]

theorem curve_congr (he : x K^n ∣ P-Q) (f : K[X]) :
    Agree n (atCurve f P) (atCurve f Q) := by
  have ht := map_dvd (atCurve f) he
  rwa [map_pow,atCurve_x,map_sub] at ht

theorem dy_congr (he : x K^n ∣ P-Q) : x K^n ∣ pderiv 1 P-pderiv 1 Q := by
  obtain ⟨T,ht⟩ := he
  rw [← map_sub,ht]
  exact ⟨pderiv 1 T,by simp [x]⟩

structure Quartic (U : Plane K) (ζ μ : Fin 4 → K[X]) : Prop where
  monic : MonicY U 4
  band : Band U 4
  fits : ∀ i, X^7 ∣ atCurve (ζ i) U
  slope : ∀ i, Agree 7 (atCurve (ζ i) (pderiv 1 U)*μ i) (C (mass ζ μ))

theorem Family.quartic (h : Family P Q J ξ ζ μ) : ∃ U, Quartic U ζ μ := by
  let U := product ζ
  have hm := product_monic ζ
  have hu : MonicY (cut7 U) 4 := by
    constructor
    · intro d hd
      apply hm.bound d
      rw [MvPolynomial.mem_support_iff,cut7_coeff] at hd
      split at hd
      · exact MvPolynomial.mem_support_iff.mpr hd
      exact (hd rfl).elim
    rw [← hm.top]
    ext i
    rw [slice_coeff,entry,cut7_coeff,idx_left]
    split
    · rw [slice_coeff,entry]
    rw [hm.top,coeff_one,ite_eq_right (by omega)]
  have hh (d : Exponent) (hd : d ∈ (cut7 U).support) :
      d 0+d 1 ≤ 4 ∧ d 0+d 1 ≡ 4 [MOD 3] := by
    have he := hu.bound _ hd
    rw [wt_axis] at he
    rw [MvPolynomial.mem_support_iff,cut7_coeff] at hd
    split at hd <;> rename_i hl
    · apply h.triangle (by omega) hl
      rw [slice_coeff,entry,idx_eta]
      exact hd
    exact (hd rfl).elim
  refine ⟨cut7 U,hu,⟨?_,?_⟩,?_,?_⟩
  · intro d hd
    rw [wt_dir,mul_one,mul_one]
    exact_mod_cast (hh d hd).1
  · intro d hd
    have := (hh d hd).2
    unfold Nat.ModEq at this
    norm_num
    omega
  · intro i
    apply (curve_congr (cut7_congr U) (ζ i)).dvd
    rw [show U = product ζ from rfl,root_product]
    exact dvd_zero _
  intro i
  exact ((curve_congr (dy_congr (cut7_congr U)) (ζ i)).mul (.refl _)).trans (h.lagrange i)

end J2.FourClusters
