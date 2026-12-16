module

public import J2.RationalMinors.Budget
public import J2.GD.Orders

/-! # A maximal pole forces a coefficient at the opposite end -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

/-- When every other place is regular, a pole bound also bounds the
difference of the degrees of the denominator and numerator. -/
theorem single [IsAlgClosed K] (hf : f ≠ 0) (hg : g ≠ 0)
    (hz : h*f.rootMultiplicity 0 ≤ g.rootMultiplicity 0+n)
    (ho : ∀ z : K, z ≠ 0 → h*f.rootMultiplicity z ≤ g.rootMultiplicity z) :
    h*f.natDegree ≤ g.natDegree+n := by
  have hn := mul_ne_zero hg (pow_ne_zero n X_ne_zero)
  have hd : f^h ∣ g*X^n := by
    apply GD.dvd_of_orders (pow_ne_zero _ hf)
    intro z
    rw [order_pow hf,rootMultiplicity_mul hn]
    by_cases he : z = 0
    · rw [he,order_pow X_ne_zero,row_order_zero (X:K[X]),natTrailingDegree_X,mul_one]
      exact hz
    exact (ho z he).trans (Nat.le_add_right _ _)
  simpa only [natDegree_pow,natDegree_mul hg (pow_ne_zero n X_ne_zero),natDegree_X,mul_one]
    using natDegree_le_of_dvd hd hn

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀

theorem local_coeff (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 ≠ 0) (hn : A*slice P m ≠ 0)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (hi : (block M I J).det.coeff i ≠ 0) (N : ℕ) :
    ∃ B L j, Table P Q B m N d L ∧ border P = C ((slice P m).eval 0)*border B ∧
      (block L I J).det.coeff j ≠ 0 ∧ h*(A*slice P m).natTrailingDegree+j ≤ i := by
  obtain ⟨B,L,t,hb,hd⟩ := t₀.jet hp hm ht (show 0 < i+N+1 by omega)
  rw [RationalMinors.congr hd hI hJ (by omega),coeff_mul] at hi
  obtain ⟨⟨k,j⟩,hkj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  have hsum : k+j = i := Finset.mem_antidiagonal.mp hkj
  have hk : ((A*slice P m)^h).natTrailingDegree ≤ k :=
    natTrailingDegree_le_of_ne_zero (left_ne_zero_of_mul he)
  rw [trailing_pow _ hn] at hk
  exact ⟨B,L,j,lower t (by omega),hb,right_ne_zero_of_mul he,by omega⟩

theorem reverse (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir 1 b) P r) (hq : Bound (dir 1 b) Q s)
    (ht : (slice (reindex (dir 1 b) r 1 P) m).eval 0 ≠ 0)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hn : (principal M h).det ≠ 0)
    (he : h*(A*slice P m).natDegree ≤ (principal M h).det.natDegree+n) (N : ℕ) :
    ∃ B L j, Table (reindex (dir 1 b) r 1 P) (reindex (dir 1 b) s 1 Q) B m N d L ∧
      border (reindex (dir 1 b) r 1 P) = C ((slice (reindex (dir 1 b) r 1 P) m).eval 0)*border B ∧
      (principal L h).det.coeff j ≠ 0 ∧ (j:ℤ) ≤ h*(s-r)+h*h*b+n := by
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  obtain ⟨t,A',L,t',hD,hR⟩ := t₀.chart hm hp hq hI hI
  rw [cost_val] at hR
  obtain ⟨hd',hd''⟩ := hD.trailing (by decide) (i := (A*slice P m).natDegree)
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hd)
    (fun l hl => by have := le_natDegree_of_ne_zero hl; omega)
  obtain ⟨i,hi,hi'⟩ := hR.hit (by decide) (i := (principal M h).det.natDegree)
    (by change (principal M h).det.coeff _ ≠ 0; rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  obtain ⟨B,U,j,hu,hb,hj,hij⟩ := t'.local_coeff (reindex_y _ hy) hm ht hd' hI hI hi' N
  refine ⟨B,U,j,hu,hb,hj,?_⟩
  zify at hij he
  linear_combination hij + hi - (h:ℤ)*hd'' + he

end Rows

end J2.RationalMinors
