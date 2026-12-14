module

public import J2.TwoForty.Triple.Cross

/-! # Fifth-row contradiction for the paired triple splits -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue

variable {K : Type*} [Field K] {E F L R S : Plane K} {J a b w : K}

namespace Data
variable (h : Data E F L R S J a b)
include h

theorem fifth_first (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0)
    (hp : coeffX E 3 = C w) (hq : coeffX F 3 = 0) :
    (X*coeffX F 5-coeffX E 5*part1 a-leadE a b*coeffX R 5).natDegree ≤ 8 := by
  have ht := h.first.coeffX_le (i := 5) (j := 8) (by decide) (by decide)
  have hr := h.r1 he hf
  rw [h.flat.proj5 he hf hr (h.r3 he hr hp hq),h.weight,h.topR,h.left,hp] at ht
  exact degree_restore ht ((deg_prod (natDegree_C w).le (h.r2 he)).trans (by decide))

theorem fifth_second (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0)
    (hp : coeffX E 3 = C w) (hq : coeffX F 3 = 0) :
    (X^2*(leadF a b*coeffX F 5+leadF a b*coeffX F 5)-
      (leadE a b*coeffX E 5+leadE a b*coeffX E 5)*part2 a b-
        (leadE a b)^2*coeffX S 5).natDegree ≤ 18 := by
  have ht := h.second.coeffX_le (i := 5) (j := 18) (by decide) (by decide)
  have hs := h.s1 he hf
  rw [h.flat.sq.proj5 (square1 he) (square1 hf) hs (h.s3 he hf hs hp hq),
    square5 he,square5 hf,square3 he,hp,hq,map_pow,map_pow,h.weight,h.topS,h.left,h.right,
    mul_zero,add_zero,add_zero] at ht
  have hd := deg_prod (leadE_degree a b).le (natDegree_C w).le
  have hr := degree_restore ht ((deg_prod (deg_sum hd hd) (h.s2 he hf)).trans (by decide))
  rw [add_mul,← sub_sub,sub_right_comm _ _ (leadE a b^2*coeffX S 5)] at hr
  have hd₂ := deg_prod (h.phys.deg_e (i := 2) (by decide)) (natDegree_C w).le
  exact degree_restore hr ((deg_prod (deg_sum hd₂ hd₂) (part2_degree a b)).trans (by decide))

theorem impossible [CharZero K] : False := by
  obtain ⟨he,hf⟩ := h.vanish1
  obtain ⟨w,hp,hq⟩ := h.vanish3 he hf (h.r1 he hf)
  obtain ⟨a2,a6,a10,hx⟩ := h.phys.e5_shape
  obtain ⟨b1,b5,b9,b13,hy⟩ := h.phys.f5_shape
  have hj := h.phys.var5 he hf hp hq
  have ht := h.fifth_first he hf hp hq
  have hu := h.fifth_second he hf hp hq
  rw [h.left,h.right,hx,hy] at hj
  rw [hx,hy] at ht hu
  have hz := linear_five h.laws hj (read_five ht h.five)
    (read_square hu (h.last (h.s1 he hf)))
  apply h.phys.extra
  rw [← coeffX_coeff,hx]
  norm_num [e5,term_coeff,hz]

end Data

theorem Frame.no_triple [CharZero K] [IsAlgClosed K] {P Q : Plane K} {f : Polynomial K}
    (h : Frame P Q a J f) (ha : TripleAt (center a P) (center a Q) J) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs⟩ := h.system ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ho⟩ := hs.normalize
  obtain ⟨_,_,_,_,hd⟩ := ho.data_at
  exact hd.impossible

end J2.TwoForty.First
