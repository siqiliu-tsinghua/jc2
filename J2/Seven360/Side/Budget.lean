module

public import J2.Seven360.Side.Second
public import J2.RationalMinors.Budget

/-! # A principal minor in a ramified directional chart -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open RationalMinors Minors

omit [CharZero K] [IsAlgClosed K] in
theorem order {v b r₀ s₀ : ℤ} {h : ℕ} (t₀ : Rows P Q m d A L') (hv : 0 < v)
    (hy : Bound (axis 1) P m) (hm : 0 < m)
    (hp : Bound (dir (-v) b) P r₀) (hq : Bound (dir (-v) b) Q s₀)
    (ht : (slice (reindex (dir (-v) b) r₀ 1 P) m).eval 0 = 1)
    (hd : A*slice P m ≠ 0) (hh : h ≤ d+1)
    (hl : ∀ {B L}, Minors.Table (reindex (dir (-v) b) r₀ 1 P)
      (reindex (dir (-v) b) s₀ 1 Q) B m n d L →
      border B = border (reindex (dir (-v) b) r₀ 1 P) →
      X^l ∣ (principal L h).det ∧ (principal L h).det.coeff l ≠ 0) :
    (principal L' h).det ≠ 0 ∧
    (h:ℤ)*(A*slice P m).rootMultiplicity 0*v+l =
      ((principal L' h).det.rootMultiplicity 0:ℤ)*v+h*(s₀-r₀)+h*h*b := by
  have hI : ∀ i : Fin h, i.val ≤ d := fun i => by omega
  obtain ⟨t,A',L,t',hD,hR⟩ := t₀.chart hm hp hq hI hI
  rw [cost_val] at hR
  have H := lowest hd 0
  rw [map_zero,add_zero,comp_X] at H
  obtain ⟨hn,he⟩ := hD.trailing (neg_ne_zero.mpr hv.ne') H.1
    (fun i hi => mul_le_mul_of_nonpos_right (by have := H.2 i hi; omega) (by omega))
  have hy' := reindex_y (w := dir (-v) b) r₀ hy
  obtain ⟨i,hi,hile⟩ := t'.witness hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).2)
  have hl' := t'.divisible hy' hm ht hn hI hI (n := n) (l := l)
    (fun t hb => (hl t hb).1)
  obtain ⟨j,_,hj⟩ := hR.back hi
  have hn' : (principal L' h).det ≠ 0 := fun h => hj (by change (principal L' _).det.coeff _ = 0; rw [h,coeff_zero])
  have H' := lowest hn' 0
  rw [map_zero,add_zero,comp_X] at H'
  obtain ⟨hn'',he'⟩ := hR.trailing (neg_ne_zero.mpr hv.ne') H'.1
    (fun i hi => mul_le_mul_of_nonpos_right (by have := H'.2 i hi; omega) (by omega))
  have hv := le_antisymm ((natTrailingDegree_le_of_ne_zero hi).trans hile) (xt_of_dvd hn'' hl')
  rw [hv,Nat.cast_add,Nat.cast_mul] at he'
  refine ⟨hn',?_⟩
  linear_combination he' - (h:ℤ)*he

end Side

end J2.Seven360
