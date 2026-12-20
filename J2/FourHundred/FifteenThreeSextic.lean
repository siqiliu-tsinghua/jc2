module

public import J2.FourHundred.FifteenThreeEdgeSolve

/-! # The quadratic part and the four remainders of the sextic -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable {τ h s r c : K[X]}

structure Degrees (τ h s r c : K[X]) : Prop where
  tau : τ.natDegree ≤ 1
  constant : h.natDegree ≤ 0
  mid : s.natDegree ≤ 2
  sharp : r.natDegree = 4
  last : c.natDegree ≤ 3

structure Sextic (P : Plane K) (τ h s r c : K[X]) : Prop extends Degrees τ h s r c where
  four : slice P 4 = 3*τ
  three : slice P 3 = h
  two : slice P 2 = 3*τ^2+s
  one : slice P 1 = h*τ+r
  bottom : slice P 0 = τ^3+s*τ+c

private theorem drop (hd : f.natDegree ≤ n+1) (hz : f.coeff (n+1) = 0) :
    f.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases (show n+1 ≤ i by omega).eq_or_lt with e|e
  · rwa [← e]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem System.sextic [CharZero K] (w : System P Q J) : ∃ τ h s r c, Sextic P τ h s r c := by
  let τ := C (3:K)⁻¹*slice P 4
  let h := slice P 3
  let s := slice P 2-3*τ^2
  let r := slice P 1-h*τ
  let c := slice P 0-(τ^3+s*τ)
  have hτ : τ.natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans (line_degree w.small (by decide))
  have hh : h.natDegree ≤ 0 := by
    apply drop
    · apply drop (line_degree w.small (by decide))
      rw [slice_coeff]
      exact w.gap_two.1
    · rw [slice_coeff]
      exact w.gap_seven
  have hp : (slice P 2).natDegree ≤ 2 := by
    apply drop (line_degree w.small (by decide))
    rw [slice_coeff]
    exact w.gap_one.1
  have hs : s.natDegree ≤ 2 := by
    unfold s
    compute_degree; omega
  have hr : (slice P 1).natDegree = 4 := by
    apply le_antisymm (line_degree w.small (by decide))
    apply le_natDegree_of_ne_zero
    rw [slice_coeff]
    exact w.sharp
  have hc : (slice P 0).natDegree ≤ 3 := by
    apply drop (line_degree w.small (by decide))
    rw [slice_coeff]
    exact w.gap_four.1
  refine ⟨τ,h,s,r,c,⟨hτ,hh,hs,?_,?_⟩,?_,rfl,?_,?_,?_⟩
  · have hv : (h*τ).natDegree ≤ 1 := by compute_degree; omega
    unfold r
    rw [natDegree_sub_eq_left_of_natDegree_lt
      (by omega),hr]
  · unfold c
    compute_degree; omega
  · dsimp only [τ]
    rw [← mul_assoc,← show C (3:K) = 3 by rw [map_ofNat],← map_mul,
      mul_inv_cancel₀ (by norm_num : (3:K) ≠ 0),map_one,one_mul]
  · unfold s; ring
  · unfold r; ring
  · unfold c; ring

end J2.FourHundred.FifteenThree
