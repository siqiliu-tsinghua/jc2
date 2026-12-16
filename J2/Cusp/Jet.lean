module

public import J2.Cusp.Tangent

/-! # A linear relation up to twice the order on the special fibre -/

@[expose] public section
noncomputable section
namespace J2.Cusp
open Polynomial Pivot

variable {K : Type*} [Field K] {P Q : Plane K} {p q f g A B G : K[X]}
  {m n i j k d b w : ℕ} {J z a c : K}
variable [CharZero K] [IsAlgClosed K]

def GoodJet (P : Plane K) : Prop :=
  entry P 1 0 ≠ 0 ∨ entry P 1 1 ^ 2 ≠ 4 * entry P 0 2 * entry P 2 0

omit [CharZero K] [IsAlgClosed K] in
theorem low (hp : Starts P m) (hm : 2 ≤ m) (hw : m ≤ w+1) (hz : w < m → entry P 1 0 = 0) :
    Top (inward 1 w) P (-(m:ℤ)) := by
  refine top_of_mem ?_ hp.mem (by simp [wt_inward])
  intro v hv
  rw [wt_inward,one_mul,← Nat.cast_mul]
  by_cases h : v 0 = 0
  · have := hp.le hv h
    rw [h,mul_zero]
    omega
  by_cases h₁ : v 0 = 1
  · have hh : entry P (v 0) (v 1) ≠ 0 := by
      rw [entry,idx_eta]
      exact MvPolynomial.mem_support_iff.mp hv
    rw [h₁,mul_one]
    by_contra! he
    exact hh (by rw [h₁,show v 1 = 0 by omega,hz (by omega)])
  have := Nat.mul_le_mul_left w (by omega : 2 ≤ v 0)
  omega

omit [CharZero K] in
theorem good_weight (hp : Starts P m) (hm : 2 ≤ m) (h : GoodJet P) :
    ∃ w : ℕ, 0 < w ∧ m ≤ w+1 ∧ Top (inward 1 w) P (-(m:ℤ)) ∧
      Simple (profile 0 (face (inward 1 w) (-(m:ℤ)) P)) := by
  by_cases h₁ : entry P 1 0 ≠ 0
  · refine ⟨m,by omega,by omega,low hp hm (by omega) (by omega),simple_low ?_ ?_⟩
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      apply beyond
      have := Nat.mul_le_mul_left m (by omega : 2 ≤ i)
      omega
    rw [at_weight (j := 0) (by omega),beyond (i := 2) (by omega),mul_zero]
    exact pow_ne_zero _ h₁
  have ht := h.resolve_left h₁
  refine ⟨m-1,by omega,by omega,low hp hm (by omega) (fun _ => not_ne_iff.mp h₁),
    simple_low ?_ ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    apply beyond
    have := Nat.mul_le_mul_left (m-1) (by omega : 3 ≤ i)
    omega
  rw [at_weight (j := 1) (by omega),at_weight (j := m) (by omega)]
  rcases hm.eq_or_lt with h₂ | h₂
  · subst m
    rwa [at_weight (j := 0) (by decide)]
  have hv : entry P 0 2 = 0 := by
    rw [entry,← border_coeff]
    exact coeff_eq_zero_of_lt_natTrailingDegree (by rwa [hp.ord])
  rw [hv,mul_zero,zero_mul] at ht
  rwa [beyond (i := 2) (by omega),mul_zero]

omit [CharZero K] [IsAlgClosed K] in
theorem shear (he : jac P Q = MvPolynomial.C J*x K^d) (c : K) :
    jac P (Q-MvPolynomial.C c*P) = MvPolynomial.C J*x K^d := by
  rw [← he]
  simp only [jac,map_sub,MvPolynomial.pderiv_C_mul]
  ring

theorem flat (hd : 4 ≤ d) (hp : Starts P m) (hm : 2 ≤ m) (h : GoodJet P)
    (hq : entry Q 0 0 = 0) (hj : J ≠ 0) (he : jac P Q = MvPolynomial.C J*x K^d) :
    ∃ c : K, ∀ i < 2*m, entry Q 0 i = c * entry P 0 i := by
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := good_weight hp hm h
  let c := entry Q 0 m / entry P 0 m
  have hn : entry P 0 m ≠ 0 := MvPolynomial.mem_support_iff.mp hp.mem
  have hz : entry P 0 0 = 0 := by
    rw [entry,← border_coeff]
    exact coeff_eq_zero_of_lt_natTrailingDegree (by rw [hp.ord]; omega)
  have ht := high hw (by omega : 0 < m) h₁ (by have := Nat.mul_le_mul_right w hd; omega)
    h₂ hn h₃ (by rw [entry_sub,entry_scale,hz,mul_zero,hq,sub_zero])
    (by rw [entry_sub,entry_scale,show c * entry P 0 m = entry Q 0 m from div_mul_cancel₀ _ hn,
      sub_self]) hj (shear he c)
  refine ⟨c,fun i hi => ?_⟩
  by_contra h'
  have hv := ht (idx 0 i) (MvPolynomial.mem_support_iff.mpr (show
    entry (Q-MvPolynomial.C c*P) 0 i ≠ 0 by rw [entry_sub,entry_scale]; exact sub_ne_zero.mpr h'))
  rw [wt_inward,idx_left,idx_right] at hv
  omega

end J2.Cusp
