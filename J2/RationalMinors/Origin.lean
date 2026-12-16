module

public import J2.RationalMinors.Poles

/-! # Exact pole order from a leading principal minor in a finite chart -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Residue Minors

variable {K : Type*} [Field K] {P Q B R S T U V : Plane K}
    {f g p q A D : K[X]} {a b e r s t u v : ℤ} {i j h k m n l d E F N : ℕ}
    {I J : Fin h → ℕ} {M L : ℕ → K[X]}

namespace Rows
variable (t₀ : Rows P Q m d A M)
include t₀

theorem divisible (hp : Bound (axis 1) P m) (hm : 0 < m)
    (ht : (slice P m).eval 0 = 1) (hn : A*slice P m ≠ 0)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (hl : ∀ {B L}, Table P Q B m n d L → border B = border P → X^l ∣ (block L I J).det) :
    X^(h*(A*slice P m).natTrailingDegree+l) ∣ (block M I J).det := by
  let N := h*(A*slice P m).natTrailingDegree+l+n+1
  obtain ⟨B,L,t,hb,hd⟩ := t₀.jet hp hm (by rw [ht]; exact one_ne_zero)
    (show 0 < N by omega)
  rw [ht,map_one,one_mul] at hb
  have he := hl (lower t (by omega)) hb.symm
  have hh : X^(h*(A*slice P m).natTrailingDegree) ∣ (A*slice P m)^h := by
    rw [← trailing_pow _ hn]; exact dvd_of_xt le_rfl
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [RationalMinors.congr hd hI hJ (by omega)]
  exact X_pow_dvd_iff.mp (by rw [pow_add]; exact mul_dvd_mul hh he) _ hi

theorem origin (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-1) b) P r) (hq : Bound (dir (-1) b) Q s)
    (ht : (slice (reindex (dir (-1) b) r 1 P) m).eval 0 = 1)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hl : ∀ {B L}, Table (reindex (dir (-1) b) r 1 P)
      (reindex (dir (-1) b) s 1 Q) B m n d L →
      border B = border (reindex (dir (-1) b) r 1 P) →
      X^l ∣ (principal L h).det ∧ (principal L h).det.coeff l ≠ 0) :
    (principal M h).det ≠ 0 ∧
    (h:ℤ)*(A*slice P m).rootMultiplicity 0+l =
      ((principal M h).det.rootMultiplicity 0:ℤ)+h*(s-r)+h*h*b := by
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  obtain ⟨t,A',L,t',hD,hR⟩ := t₀.chart hm hp hq hI hI
  rw [cost_val] at hR
  have H := lowest hd 0
  rw [map_zero,add_zero,comp_X] at H
  obtain ⟨hn,he⟩ := hD.trailing (by decide) H.1 H.2
  have hy' := reindex_y (w := dir (-1) b) r hy
  obtain ⟨i,hi,hile⟩ := t'.witness hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).2)
  have hl' := t'.divisible hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).1)
  obtain ⟨j,_,hj⟩ := hR.back hi
  have hn' : (principal M h).det ≠ 0 := fun h => hj (by change (principal M _).det.coeff _ = 0; rw [h,coeff_zero])
  have H' := lowest hn' 0
  rw [map_zero,add_zero,comp_X] at H'
  obtain ⟨hn'',he'⟩ := hR.trailing (by decide) H'.1 H'.2
  have hv := le_antisymm ((natTrailingDegree_le_of_ne_zero hi).trans hile) (xt_of_dvd hn'' hl')
  rw [hv,Nat.cast_add,Nat.cast_mul] at he'
  refine ⟨hn',?_⟩
  linear_combination he' - (h:ℤ)*he

end Rows

end J2.RationalMinors
