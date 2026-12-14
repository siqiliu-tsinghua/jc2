module

public import J2.TwoForty.Triple.Low

/-! # Bounds for the cross terms in the fifth row -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {E F L R S : Plane K} {J a b w : K}

theorem leading_ne (a b : K) : leadE a b ≠ 0 := by
  intro ht
  have hd := leadE_degree a b
  simp [ht] at hd

theorem small_square {P U : Polynomial K}
    (ht : (P-leadE a b^2*U).natDegree ≤ 18)
    (hp : P.natDegree ≤ 18) (hz : U.coeff 0 = 0) : U = 0 := by
  have hd := part_bound (k := 0) ht hp (by rw [natDegree_pow,leadE_degree])
    (pow_ne_zero _ (leading_ne a b))
  rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),hz,map_zero]

namespace Data
variable (h : Data E F L R S J a b)
include h

theorem s1 (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) :
    coeffX S 1 = 0 := by
  have ht := h.second.coeffX_le (i := 1) (j := 18) (by decide) (by decide)
  rw [h.flat.sq.proj1,square1 he,square1 hf,map_pow,map_pow,h.left] at ht
  exact small_square ht (by simp) h.zero1

theorem s3 (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) (hs : coeffX S 1 = 0)
    (hp : coeffX E 3 = C w) (hq : coeffX F 3 = 0) : coeffX S 3 = 0 := by
  have ht := h.second.coeffX_le (i := 3) (j := 18) (by decide) (by decide)
  rw [h.flat.sq.proj3 _ (square1 he) hs,square3 he,square3 hf,hp,hq,map_pow,map_pow,
    h.left,h.topS] at ht
  have hd := deg_prod (leadE_degree a b).le (natDegree_C w).le
  exact small_square ht (deg_diff (by simp)
    ((deg_prod (deg_sum hd hd) (part2_degree a b)).trans (by decide))) h.zero3

theorem r2 (he : coeffX E 1 = 0) : (coeffX R 2).natDegree ≤ 4 := by
  have ht := h.first.coeffX_le (i := 2) (j := 13) (by decide) (by decide)
  rw [h.flat.proj2 _ he,h.weight,h.topR,h.left] at ht
  apply part_bound ht _ (by rw [leadE_degree]) (leading_ne a b)
  exact deg_diff (deg_prod natDegree_X.le (h.phys.deg_f (by decide)))
    (deg_prod (h.phys.deg_e (by decide)) (part1_degree a))

theorem s2 (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) :
    (coeffX S 2).natDegree ≤ 8 := by
  have ht := h.second.coeffX_le (i := 2) (j := 26) (by decide) (by decide)
  rw [h.flat.sq.proj2 _ (square1 he),map_pow,map_pow,h.weight,h.topS,h.left] at ht
  apply part_bound ht _ (by rw [natDegree_pow,leadE_degree]) (pow_ne_zero _ (leading_ne a b))
  have he2 := square2_degree (E := E) (by rw [h.left,leadE_degree])
    (h.phys.deg_e (by decide)) he
  have hf2 := square2_degree (E := F) (by rw [h.right,leadF_degree])
    (h.phys.deg_f (by decide)) hf
  exact deg_diff (deg_prod (natDegree_X_pow 2).le hf2) (deg_prod he2 (part2_degree a b))

end Data

end J2.TwoForty.First
