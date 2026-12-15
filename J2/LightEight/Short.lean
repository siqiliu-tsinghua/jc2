module

public import J2.LightEight.Columns

/-! # The mean and degree bounds for the second and third centered rows -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}

def mid (w : K) := X+C w-1
def gap (w : K) := 2*w-1
def prod (w : K) := w*(w-1)

theorem mid_degree (w : K) : (mid w).natDegree ≤ 1 := by
  unfold mid
  compute_degree

namespace Table
variable (o : Table w b t E F G H)
include o

theorem fdeg : F.natDegree ≤ 3 :=
  trimAt (k := 3) (j := 2) (w := w) (by have := o.first; omega) rfl (fun _ => o.col10)

theorem gdeg : G.natDegree ≤ 6 :=
  trimAt (k := 5) (j := 3) (w := w) (by have := o.second; omega) rfl (fun _ => o.col20)

theorem hdeg : H.natDegree ≤ 9 :=
  trimAt (k := 7) (j := 4) (w := w) (by have := o.third; omega) rfl (fun _ => o.col30)

theorem mean : F = mid w + span K*E := by
  have hd : (F-span K*E).natDegree < 2*2 := by
    compute_degree
    all_goals have := o.fdeg; have := o.affine; have := span_degree (K := K); omega
  have he := linear_ends (trimAt (j := 2) (w := w) hd rfl (fun _ => o.col11))
  apply sub_eq_iff_eq_add.mp
  rw [he]
  simp [ends,chord,mid,span,o.zero,o.one]
  ring

theorem variance : (var₂ F G).natDegree ≤ 4 := by
  have hd : (G-span K*E*F).natDegree < 2*4 := by
    compute_degree
    all_goals have := o.fdeg; have := o.gdeg; have := o.affine
              have := span_degree (K := K); omega
  have he : (G-span K*E*F).natDegree ≤ 4 :=
    trimAt (j := 3) (w := w) hd rfl (fun _ => o.col21)
  rw [show var₂ F G = G-span K*E*F-mid w*F by rw [var₂,o.mean]; ring]
  exact (natDegree_sub_le _ _).trans (max_le he
    (natDegree_mul_le.trans (Nat.add_le_add (mid_degree w) o.fdeg)))

theorem skew : (var₃ F G H).natDegree ≤ 7 := by
  have hd : (H-span K*E*G).natDegree < 2*6 := by
    compute_degree
    all_goals have := o.hdeg; have := o.gdeg; have := o.affine
              have := span_degree (K := K); omega
  have he : (H-span K*E*G).natDegree ≤ 7 :=
    trimAt (j := 4) (w := w) hd rfl (fun _ => o.col31)
  rw [show var₃ F G H = H-span K*E*G-(2*F*var₂ F G+mid w*G) by
    rw [var₃,var₂,o.mean]; ring]
  apply (natDegree_sub_le _ _).trans (max_le he ?_)
  compute_degree
  all_goals have := o.variance; have := o.gdeg; have := o.fdeg; have := mid_degree w; omega

end Table

end J2.LightEight
