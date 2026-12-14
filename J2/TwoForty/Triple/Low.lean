module

public import J2.TwoForty.Triple.Project

/-! # Eliminating the first and third odd rows -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {E F L R S : Plane K} {J a b w : K}

namespace Data
variable (h : Data E F L R S J a b)
include h

theorem vanish1 [CharZero K] : coeffX E 1 = 0 ∧ coeffX F 1 = 0 := by
  obtain ⟨a2,a6,hp⟩ := h.phys.e1_shape
  obtain ⟨b1,b5,b9,hq⟩ := h.phys.f1_shape
  have hj := h.phys.var1
  rw [h.left,h.right,hp,hq] at hj
  have ht := h.first.coeffX_le (i := 1) (j := 7) (by decide) (by decide)
  rw [h.flat.proj1,h.weight,h.left,h.topR,hp,hq] at ht
  rw [hp,hq]
  exact linear_one h.laws hj (read_one ht h.one)

theorem r1 (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) :
    coeffX R 1 = 0 := by
  have ht := h.first.coeffX_le (i := 1) (j := 7) (by decide) (by decide)
  rw [h.flat.proj1,h.left,he,hf] at ht
  exact degree_zero ht (by simp) (by rw [leadE_degree]; decide)

theorem vanish3 [CharZero K] (he : coeffX E 1 = 0) (hf : coeffX F 1 = 0) (hr : coeffX R 1 = 0) :
    ∃ w, coeffX E 3 = C w ∧ coeffX F 3 = 0 := by
  obtain ⟨a0,a4,a8,hp⟩ := h.phys.e3_shape
  obtain ⟨b3,b7,b11,hq⟩ := h.phys.f3_shape
  have hj := h.phys.var3 he hf
  rw [h.left,h.right,hp,hq] at hj
  have ht := h.first.coeffX_le (i := 3) (j := 7) (by decide) (by decide)
  rw [h.flat.proj3 F he hr,h.weight,h.left,h.topR,hp,hq] at ht
  rw [hp,hq]
  exact ⟨a0,linear_three h.laws hj (read_three ht)⟩

theorem r3 (he : coeffX E 1 = 0) (hr : coeffX R 1 = 0)
    (hp : coeffX E 3 = C w) (hq : coeffX F 3 = 0) : coeffX R 3 = 0 := by
  have ht := h.first.coeffX_le (i := 3) (j := 7) (by decide) (by decide)
  rw [h.flat.proj3 F he hr,h.left,h.topR,hp,hq] at ht
  apply degree_zero ht _ (by rw [leadE_degree];decide)
  exact deg_diff (by simp)
    ((deg_prod (natDegree_C w).le (part1_degree a)).trans (by decide))

end Data

end J2.TwoForty.First
