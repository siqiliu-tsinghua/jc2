module

public import J2.SevenNine.Edge

/-! # Remove the free second-layer coefficient by a constant shear -/

@[expose] public section
noncomputable section
namespace J2.SevenNine
open Polynomial

variable {K : Type*} [Field K] {P Q U V H T B R S A D W L : Plane K}
    {z J a b c d e v s : K} {f g u G : Polynomial K} {i j k m n r : ℕ} {δ : Light.Duo K}

local notation "ω" => dir 2 1

structure Ready (P Q : Plane K) (u : K[X]) (J : K) : Prop where
  ph : Bound ω P 7
  qh : Bound ω Q 9
  pm : entry P 0 7 = 1
  qm : entry Q 0 9 = 1
  an : entry P 1 5 ≠ 0
  q31 : entry Q 3 1 = 0
  un : u.coeff 0 ≠ 0
  ud : u.natDegree ≤ 5
  edge : Edge P Q u
  equation : 2*jac P Q = MvPolynomial.C J*arg u

theorem outside (hp : Bound ω P n) (hi : n < 2*i+j) : entry P i j = 0 := by
  by_contra hn
  have ht := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at ht
  omega

theorem Edge.shear (h : Edge P Q u) (hp : Bound ω P 7) (z : K) :
    Edge P (Q-MvPolynomial.C z*P) u := by
  have hi (i j : ℕ) (he : 7 < 2*i+j) := outside (n := 7) hp he
  refine ⟨h.p3,h.p2,h.p1,?_,?_,?_,?_⟩
  · rw [entry_sub,entry_scale,h.q4,hi 4 0 (by decide),mul_zero,sub_zero]
  · rw [entry_sub,entry_scale,h.p3,entry_sub,entry_scale,hi 4 1 (by decide)]
    linear_combination h.q3
  · simp only [entry_sub,entry_scale,hi 4 1 (by decide)]
    linear_combination h.q2-z*h.p2
  · simp only [entry_sub,entry_scale,hi 4 1 (by decide),hi 3 2 (by decide)]
    linear_combination h.q1-z*h.p1

theorem Mid.shear [CharZero K] (h : Mid P Q u J) : ∃ V, Ready P V u J := by
  let t := entry Q 3 1/entry P 3 1
  refine ⟨Q-MvPolynomial.C t*P,h.ph,h.qh.sub ((h.ph.C_mul t).mono (by decide)),?_,?_,
    h.crown.an,?_,by rw [coeff_zero_eq_eval_zero]; exact h.un,h.ud,h.edge.shear h.ph t,?_⟩
  · rw [← slice_coeff,h.pm,coeff_one_zero]
  · rw [entry_sub,entry_scale,outside (n := 7) h.ph (by decide),mul_zero,sub_zero,
      ← slice_coeff,h.qm,coeff_one_zero]
  · rw [entry_sub,entry_scale,div_mul_cancel₀ _ h.crown.cn,sub_self]
  rw [jac_sub_right,jac_C_mul_right,jac_self,mul_zero,sub_zero,h.equation]

end J2.SevenNine
