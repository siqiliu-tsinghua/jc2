module

public import J2.SevenNine.Origin

/-! # Seven boundary equations forced by regularity at the zero section -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

local notation "ω" => dir 2 1

structure Edge (P Q : Plane K) (u : K[X]) : Prop where
  p3 : entry P 3 0 = 0
  p2 : entry P 2 0 + entry P 3 1*u.coeff 5 = 0
  p1 : entry P 1 0 + entry P 2 1*u.coeff 5 + entry P 3 1*u.coeff 4 = 0
  q4 : entry Q 4 0 = 0
  q3 : entry Q 3 0 + entry Q 4 1*u.coeff 5 = 0
  q2 : entry Q 2 0 + entry Q 3 1*u.coeff 5 + entry Q 4 1*u.coeff 4 = 0
  q1 : entry Q 1 0 + entry Q 2 1*u.coeff 5 + entry Q 3 1*u.coeff 4 +
    entry Q 4 1*u.coeff 3 + entry Q 3 2*u.coeff 5^2 = 0

private theorem conv (f g : Polynomial K) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j*g.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k)]

set_option maxHeartbeats 600000 in
theorem Mid.edge (h : Mid P Q u J) : Edge P Q u := by
  have hp := natDegree_le_iff_coeff_eq_zero.mp (degree (n := 7) h.ph 1)
  have hq := natDegree_le_iff_coeff_eq_zero.mp (degree (n := 9) h.qh 1)
  have hu := natDegree_le_iff_coeff_eq_zero.mp h.ud
  have p (i : ℕ) (hi : 0 < i) := h.lp.two h.ph h.ud hi (by decide) (by omega)
  have q (i : ℕ) (hi : 1 < i) := h.lq.two h.qh h.ud (i := i) (by omega) (by decide) (by omega)
  have hz := h.lq.short (i := 1) (k := 3) h.qh h.ud (by decide) (by decide) (by decide)
  have hh : (slice Q 2*u^2).coeff 13 = entry Q 3 2*u.coeff 5^2 := by
    have hs : (slice Q 2).natDegree ≤ 3 := degree (n := 9) h.qh 2
    have ht : (u^2).natDegree ≤ 10 := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h.ud)
    rw [show 13 = 3+10 by decide,coeff_mul_add_eq_of_natDegree_le hs ht,slice_coeff,
      pow_two u,show 10 = 5+5 by decide,coeff_mul_add_eq_of_natDegree_le h.ud h.ud,pow_two]
  have hl : entry Q 1 0 + (slice Q 1*u).coeff 7 + entry Q 3 2*u.coeff 5^2 = 0 := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
      pow_one,show 6*0+1 = 1 by decide,show 6*1+1 = 7 by decide,
      show 6*2+1 = 13 by decide,hh,slice_coeff] using hz
  have a₁ := p 1 (by decide)
  have a₂ := p 2 (by decide)
  have a₃ := p 3 (by decide)
  have b₂ := q 2 (by decide)
  have b₃ := q 3 (by decide)
  have b₄ := q 4 (by decide)
  norm_num [conv,Finset.sum_range_succ,hu,hp,hq,← add_assoc] at a₁ a₂ a₃ b₂ b₃ b₄ hl
  simp only [slice_coeff] at a₁ a₂ b₂ b₃ hl
  exact ⟨a₃,a₂,a₁,b₄,b₃,b₂,hl⟩

end J2.SevenNine
